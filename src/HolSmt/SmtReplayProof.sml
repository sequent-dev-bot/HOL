(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtReplayProof :> SmtReplayProof =
struct
  open SmtReplayGraph SmtReplayResolve
  structure G = SmtReplayGraph
  val ERR = Feedback.mk_HOL_ERR "SmtReplayProof"

  structure O = SmtReplayRuleObservation
  datatype boundary = Empty | Leaf of int | Split of boundary * boundary
  type witness_id = IntInf.int option ref
  val witness_serial = Synchronized.var "SmtReplayProof.witness_serial"
    (0 : IntInf.int)

  datatype closed_conversion = ClosedConversion of
    {graph : G.graph,scope : G.scope,source : G.node,target : G.node,
     theorem : Thm.thm,template_limit : int,identity : witness_id}
  datatype leaf = Source of G.node | Definition of G.node * Term.term
    | ConversionWitness of closed_conversion

  type compact_assembly = {proof:Thm.thm,tree:boundary,law:Thm.thm}
  type witness_lookup =
    {remaining : IntInf.int ref, count : int,
     slots : (IntInf.int -> int option) option ref}
  datatype legacy_template = FixedTemplate
    | ScopedTemplate of SmtResource.step_budget
  datatype block = Block of
    {graph : G.graph, scope : G.scope,
     nodes : (int,G.node * Term.term) Redblackmap.dict,
     names : Term.term HOLset.set * legacy_template,
     leaves : leaf vector, tree : boundary, context : Term.term,
     projections : Thm.thm vector,
     leaf_index : (Term.term,int list) Redblackmap.dict option,
     witness_index : witness_lookup option,
     definitions : (int,int) Redblackmap.dict,
     source_count : int, template_limit : int,
     assembly : compact_assembly option ref}
  datatype edge = Edge of {theorem : Thm.thm}

  fun clean theorem =
    let val (oracles, _) = Tag.dest_tag (Thm.tag theorem) in
      List.all (fn oracle => oracle = "DISK_THM") oracles andalso
      List.null (Tag.axioms_of (Thm.tag theorem))
    end

  fun conversion_source (ClosedConversion {source,...}) = source
  fun conversion_target (ClosedConversion {target,...}) = target
  fun conversion_proof (ClosedConversion {theorem,...}) = theorem

  (* The old node retains its original ID. *)
  fun record_typed_conversion graph scope
      {source,source_view,target,target_view,theorem,template_limit} =
    let
      val _ = if template_limit > 0 then () else
        raise ERR "record_conversion" "nonpositive template limit"
      fun bound metric =
        let val remaining = ref (template_limit-3)
            fun node current =
              case G.unfolded_nodes graph metric template_limit current of
                SOME count => if count <= !remaining then
                    remaining := !remaining-count
                  else raise ERR "record_conversion" "conversion exceeds cap"
              | NONE => raise ERR "record_conversion" "unknown syntax metric"
        in List.app node [#node source_view,#node target_view] end
      val _ = List.app bound [G.RawNodes,G.BinderInclusiveNodes]
      val _ = if null (Thm.hyp theorem) andalso clean theorem then () else
        raise ERR "record_conversion" "conversion is not clean and closed"
      val (left,right) = boolSyntax.dest_eq (Thm.concl theorem)
      val _ = if Portable.pointer_eq (left,G.representative graph source)
          andalso Portable.pointer_eq (right,G.representative graph target)
        then () else raise ERR "record_conversion" "exact endpoints differ"
      val remaining = ref template_limit
      fun types [] = ()
        | types (ty::rest) =
            if !remaining = 0 then raise ERR "record_conversion" "type cap"
            else (remaining := !remaining-1;
              if Type.is_vartype ty then types rest
              else types (#2 (Type.dest_type ty) @ rest))
      val reachable = G.reachable graph [#node source_view,#node target_view]
      val portfolio = List.map (G.type_of graph) reachable
      val _ = types portfolio
      val _ = if G.type_id graph source = G.type_id graph target then () else
        raise ERR "record_typed_conversion" "cached endpoint types differ"
    in ClosedConversion {graph = graph,scope = scope,source = source,
      target = target,theorem = theorem,template_limit = template_limit,
      identity = ref NONE} end

  (* Completed realization drops the block's assembly cache. *)
  fun retire_block (Block {assembly,...}) = assembly := NONE

  fun name (Block {nodes, ...}) node =
    case Redblackmap.peek (nodes, G.node_id node) of
      SOME (_, variable) => variable
    | NONE => raise ERR "name" "node outside frozen block"

  fun context (Block {context, ...}) = context
  fun template_limit (Block {template_limit,...}) = template_limit
  fun scope (Block {scope,...}) = scope

  fun sources (Block {leaves,source_count,...}) =
    List.tabulate (source_count,fn index =>
      case Vector.sub (leaves,index) of Source node => node
        | _ => raise ERR "sources" "invalid recorded source leaf")

  fun theorem (_ : block) (Edge {theorem, ...}) = theorem

  fun leaf_term names (Source node) = names node
    | leaf_term names (ConversionWitness conversion) = boolSyntax.mk_eq
        (names (conversion_source conversion),
         names (conversion_target conversion))
    | leaf_term names (Definition (node, rhs)) =
        boolSyntax.mk_eq (names node, rhs)

  fun make_tree start count =
    if count = 0 then Empty
    else if count = 1 then Leaf start
    else let val half = count div 2 in
      Split (make_tree start half, make_tree (start + half) (count - half))
    end
  fun tree_term terms Empty = boolSyntax.T
    | tree_term terms (Leaf index) = Vector.sub (terms, index)
    | tree_term terms (Split (left, right)) =
        boolSyntax.mk_conj (tree_term terms left, tree_term terms right)
  fun project tree theorem =
    let
      fun collect Empty _ acc = acc
        | collect (Leaf _) proof acc = proof :: acc
        | collect (Split (left, right)) proof acc =
            let val acc = collect left (O.CONJUNCT1 proof) acc
            in collect right (O.CONJUNCT2 proof) acc end
    in List.rev (collect tree theorem []) end
  fun tree_proof proofs Empty = boolTheory.TRUTH
    | tree_proof proofs (Leaf index) = Vector.sub (proofs, index)
    | tree_proof proofs (Split (left, right)) =
        O.CONJ (tree_proof proofs left) (tree_proof proofs right)

  fun index_witnesses leaves start count =
    let
      val stop = start+count
      (* Commit a disjoint range before publishing any identity. An
         interrupted index build can leave assigned keys in its witnesses. *)
      val first = Synchronized.change_result witness_serial
        (fn next => (next,next+IntInf.fromInt count))
      fun reserve index identity =
        case !identity of SOME id => id
        | NONE =>
            let val id = first + IntInf.fromInt (index-start)
            in identity := SOME id; id end
      fun collect index entries =
        if index < start then entries
        else
          let val indexed = case Vector.sub (leaves,index) of
              ConversionWitness (ClosedConversion {identity,...}) =>
                (reserve index identity,index) :: entries
            | _ => entries
          in collect (index-1) indexed end
      val entries = Synchronized.change_result witness_serial
        (fn next => (collect (stop-1) [],next))
      val {peek,insert} = SmtResource.new_key_map IntInf.compare
        Word.fromLargeInt
      fun add (id,index) = case peek id of SOME _ => ()
        | NONE => insert (id,index)
      val _ = List.app add entries
    in peek end

  (* A refusal steers only an explicitly scoped legacy caller. The fixed
     route retains its original admission. *)
  fun template_refusal budget operation message =
    (case budget of ScopedTemplate _ => SmtResource.budget_breached ()
     | FixedTemplate => ();
     raise ERR operation message)

  fun freeze_internal sparse budget conversions graph
      {scope, roots, sources, template_limit} =
    let
      val _ = if template_limit >= 1 then () else
        raise ERR "freeze" "invalid compact template bound"
      val bounded = case budget of
          ScopedTemplate SmtResource.Unbudgeted => false
        | _ => true
      val witness_count = List.length conversions
      val _ = if bounded andalso witness_count > template_limit then
        template_refusal budget "freeze" "conversion incidence exceeds cap"
        else ()
      val conversion_roots = List.concat (List.map (fn conversion =>
        [conversion_source conversion,conversion_target conversion])
        conversions)
      val reachable =
        G.block_reachable graph (sources @ conversion_roots @ roots)
      val nodes = List.foldl (fn (node, map) =>
          Redblackmap.insert (map, G.node_id node,
            (node, G.placeholder graph node)))
        (Redblackmap.mkDict Int.compare) reachable
      fun names node =
        #2 (Redblackmap.find (nodes, G.node_id node))
      fun definitions node =
        case G.view graph node of
          G.Application (operator,operand) =>
            [Definition (node,Term.mk_comb (names operator,names operand))]
        | G.Constant _ => [Definition (node,G.representative graph node)]
        | _ => []
      val _ = List.app (fn node =>
        if Type.compare (G.type_of graph node, Type.bool) = EQUAL then ()
        else raise ERR "freeze" "source fact is not Boolean") sources
      val leaves = Vector.fromList
        (List.map Source sources @ List.map ConversionWitness conversions @
         List.concat (List.map definitions reachable))
      val leaf_terms = Vector.map (leaf_term names) leaves
      val tree = make_tree 0 (Vector.length leaves)
      val context = tree_term leaf_terms tree
      val _ = if not bounded then () else
        case SmtReplayImport.bounded_raw_size template_limit context of
          SOME _ => ()
        | NONE => template_refusal budget "freeze"
            "compact context exceeds template bound"
      val names = (Redblackmap.foldl
        (fn (_, (_, variable), set) => HOLset.add (set, variable))
        (HOLset.empty Term.compare) nodes,budget)
      val leaf_index = if not sparse then NONE else SOME (Vector.foldli
        (fn (index,term,table) => Redblackmap.insert (table,term,
          index :: Option.getOpt (Redblackmap.peek (table,term),[])))
        (Redblackmap.mkDict Term.compare) leaf_terms)
      val projections =
        if sparse then Vector.map SmtReplayRuleObservation.ASSUME leaf_terms
        else Vector.fromList
          (project tree (SmtReplayRuleObservation.ASSUME context))
      val definition_index = Vector.foldli
        (fn (index, Definition (node, _), map) =>
              Redblackmap.insert (map, G.node_id node, index)
          | (_, _, map) => map)
        (Redblackmap.mkDict Int.compare) leaves
      val source_count = List.length sources
      (* Repeated successful scans can justify building a shared index.
         A block using few witnesses keeps the original preparation cost. *)
      val witness_index =
        if witness_count >= 64 then SOME
          {remaining = ref (128 * IntInf.fromInt witness_count),
           count = witness_count, slots = ref NONE}
        else NONE
    in
      Block {graph = graph, scope = scope, nodes = nodes,
        names = names,leaves = leaves,
        tree = tree, context = context, projections = projections,
        leaf_index = leaf_index,witness_index = witness_index,
        definitions = definition_index, source_count = source_count,
        template_limit = template_limit,
        assembly = ref NONE}
    end

  fun freeze graph args = freeze_internal false FixedTemplate [] graph args

  fun freeze_conversions budget graph
      {scope,roots,sources,conversions,template_limit} =
    freeze_internal false budget conversions graph
      {scope = scope,roots = roots,sources = sources,
       template_limit = template_limit}
  val freeze_with_conversions = freeze_conversions FixedTemplate
  fun freeze_with_steering_conversions graph args =
    freeze_conversions (ScopedTemplate (SmtResource.current_budget ()))
      graph args

  fun prepare_needed_sources_with_conversions graph
      {scope,roots,sources,conversions,template_limit} =
    freeze_internal true FixedTemplate conversions graph
      {scope = scope,roots = roots,sources = sources,
       template_limit = template_limit}

  fun needed_leaves (block as Block {leaf_index,...}) edge =
    let
      val proof = theorem block edge
      val table = case leaf_index of SOME table => table
        | NONE => raise ERR "needed_sources" "not a sparse preparation block"
      fun lookup hypothesis = case Redblackmap.peek (table,hypothesis) of
          SOME indices => indices
        | NONE => raise ERR "needed_sources" "unrecorded compact hypothesis"
    in Redblackset.listItems (Redblackset.addList
      (Redblackset.empty Int.compare,
       List.concat (List.map lookup (Thm.hyp proof)))) end

  fun projection (Block {projections, ...}) index =
    Edge {theorem = Vector.sub (projections, index)}

  fun source (block as Block {source_count, ...}) index =
    if index >= 0 andalso index < source_count then projection block index
    else raise ERR "source" "unknown source occurrence"

  fun lookup_witness (block as Block {leaves,source_count,...})
      ({remaining,count,slots} : witness_lookup) identity seek missing =
    case !slots of
      SOME indexed =>
        (case !identity of NONE => missing ()
         | SOME key =>
             (case indexed key of
                SOME index => projection block index
              | NONE => missing ()))
    | NONE =>
        let
          val index = seek 0
          val remaining_scans = !remaining-IntInf.fromInt (index+1)
          val _ = if remaining_scans <= 0 then
              slots := SOME (index_witnesses leaves source_count count)
            else remaining := remaining_scans
        in projection block index end

  fun definition (block as Block {definitions, ...}) node =
    case Redblackmap.peek (definitions, G.node_id node) of
      SOME index => projection block index
    | NONE => raise ERR "definition" "node has no constructor definition"

  fun conversion (block as Block {leaves,witness_index,...})
      (plan as ClosedConversion {identity,...}) =
    let
      fun missing () =
        raise ERR "conversion" "conversion was not reserved before freeze"
      fun seek index =
        if index = Vector.length leaves then missing ()
        else case Vector.sub (leaves,index) of ConversionWitness held =>
          if Portable.pointer_eq (held,plan) then index else seek (index+1)
        | _ => seek (index+1)
    in case witness_index of NONE => projection block (seek 0)
      | SOME cache => lookup_witness block cache identity seek missing
    end

  (* Guard the proof template BEFORE free-variable collection or matching.
     No large residue is passed to these ordinary kernel/library helpers. *)
  fun guard_legacy names context budget template_limit terms =
    let
      fun inspect term =
        if Portable.pointer_eq (term, context) then ()
        else let
          val _ = case SmtReplayImport.bounded_raw_size template_limit term of
              SOME _ => ()
            | NONE => template_refusal budget "guard"
                "expanded compact proof template"
          fun visit under_binder term =
            if Term.is_var term then
              if under_binder andalso HOLset.member (names, term) then
                raise ERR "guard" "graph insertion below a binder"
              else ()
            else if Term.is_comb term then
              let val (operator, operand) = Term.dest_comb term in
                visit under_binder operator; visit under_binder operand
              end
            else if Term.is_abs term then
              visit true (#2 (Term.dest_abs term))
            else ()
          val _ = visit false term
          val variables = Term.FVL [term] (HOLset.empty Term.compare)
          (* Constructor templates mention only a few names. A merge-based
             subset check scans the frozen name set for every such template.
             Keep that traversal for larger sets, but look up small sets
             directly without changing their typed membership check. *)
          val owned = if HOLset.numItems variables <= 8 then
              HOLset.foldl (fn (variable, valid) =>
                valid andalso HOLset.member (names, variable)) true variables
            else HOLset.isSubset (variables, names)
          val _ = if owned
            then () else raise ERR "guard" "unowned compact variable"
        in () end
    in List.app inspect terms end

  (* Outside binders each variable occurrence is free. Reuse an exact
     completed visit at shared applications; under a binder the existing
     graph-name restriction and kernel free-variable query still apply. *)
  fun guard_uncapped names context terms =
    let
      fun table () = SmtPointerTable.new
        {hint=SmtReplayImport.pointer_code 4,initial=1,plateau=Array.maxLen}
      val outside = table ()
      val inside = table ()
      fun member term = HOLset.member (names,term)
      fun require_member term = if member term then () else
        raise ERR "guard" "unowned compact variable"
      fun visit below term =
        if not below andalso Portable.pointer_eq (term,context) then ()
        else if Term.is_var term then
          if not below then require_member term
          else if member term then
            raise ERR "guard" "graph insertion below a binder"
          else ()
        else if Term.is_const term then ()
        else SmtPointerTable.memo (if below then inside else outside) term
          (fn () =>
            if Term.is_comb term then
              let val (operator,operand) = Term.dest_comb term
              in visit below operator;visit below operand end
            else
              let val (_,body) = Term.dest_abs term in
                visit true body;
                if below then () else
                  HOLset.app require_member (Term.FVL [term] Term.empty_tmset)
              end)
    in List.app (visit false) terms end

  fun guard (Block {names,context,template_limit,...}) terms =
    case names of
        (members,ScopedTemplate SmtResource.Unbudgeted) =>
          guard_uncapped members context terms
      | (members,budget) =>
          guard_legacy members context budget template_limit terms

  fun checked
      (block as Block {projections, leaf_index, ...}) proof =
    let
      val _ = guard block (Thm.concl proof :: Thm.hyp proof)
      val _ = if clean proof then () else
        raise ERR "checked" "unexpected proof tags"
      fun lookup hypothesis = case leaf_index of SOME table =>
            (case Redblackmap.peek (table,hypothesis) of
               SOME (index::_) => index
             | _ => raise ERR "checked" "hypothesis outside sparse context")
        | NONE => let
          fun seek index =
            if index = Vector.length projections then
              raise ERR "checked" "hypothesis outside frozen context"
            else if Term.aconv hypothesis
                (Thm.concl (Vector.sub (projections, index))) then index
            else seek (index + 1)
        in seek 0 end
      val dependencies = List.map lookup (Thm.hyp proof)
      val lifted = List.foldl (fn (index, result) =>
        SmtReplayRuleObservation.D_PROVE_HYP
          (Vector.sub (projections, index)) result)
        proof dependencies
    in Edge {theorem = lifted} end

  (* Capture actual Hyp before lifting. Only successful leaves enter D;
     semantic rewrites are never assumed as syntax definitions. Cache the
     closed compact law and projections, not discovery callbacks. *)
  fun assemble_internal (block as Block {assembly,leaf_index,tree,
      context,projections,...}) edge =
    let
      val proof = theorem block edge
      fun build () =
        let
          val indices = case leaf_index of NONE => NONE
            | SOME _ => SOME (needed_leaves block edge)
          val chosen = Option.getOpt (indices,[])
          val terms = Vector.fromList (List.map (fn index =>
            Thm.concl (Vector.sub (projections,index))) chosen)
          fun syntax Empty = boolSyntax.T
            | syntax (Leaf index) = Vector.sub (terms,index)
            | syntax (Split (a,b)) =
                let val left=syntax a val right=syntax b
                in boolSyntax.mk_conj (left,right) end
          val boundary = case indices of NONE => tree
            | SOME _ => make_tree 0 (Vector.length terms)
          val d = case indices of NONE => context
            | SOME _ => syntax boundary
          val lifted = case indices of NONE => proof
            | SOME _ => List.foldl (fn (premise,result) =>
                SmtReplayRuleObservation.D_PROVE_HYP premise result)
                proof (project boundary (SmtReplayRuleObservation.ASSUME d))
          val law = SmtReplayRuleObservation.DISCH d lifted
          val _ = guard block [Thm.concl law]
          val result = {proof=proof,tree=boundary,law=law}:compact_assembly
          val _ = assembly := SOME result
        in result end
    in case !assembly of SOME held =>
         if Portable.pointer_eq (proof,#proof held) then held else build ()
       | NONE => build () end

  fun assemble block edge = #law (assemble_internal block edge)

  fun compose (block as Block {context, leaf_index, ...})
      operation premises =
    let
      val proofs = List.map (theorem block) premises
      val result = operation proofs
      val _ = guard block (Thm.concl result :: Thm.hyp result)
      val _ = if clean result andalso
        List.all (fn hypothesis => case leaf_index of NONE =>
            Term.aconv hypothesis context
          | SOME table => Redblackmap.inDomain (table,hypothesis))
          (Thm.hyp result) then ()
        else raise ERR "compose" "invalid common-context proof"
    in Edge {theorem = result} end

  fun constructor (block as Block {graph, ...}) node =
    case G.view graph node of
      G.Constant _ => definition block node
    | G.Application (operator, operand) =>
        compose block
          (fn [equation, operator] => SmtReplayRuleObservation.TRANS equation
              (SmtReplayRuleObservation.AP_THM operator (name block operand))
            | _ => raise ERR "constructor" "incorrect spine premises")
          [definition block node, constructor block operator]
    | _ => checked block (SmtReplayRuleObservation.REFL (name block node))

  (* Cross-block witnesses already use retained endpoints and canonical
     source hypotheses. They are not instantiated or re-abstracted here. *)
  fun realize_internal (block as Block
      {graph,nodes,leaves,leaf_index,...})
      resolution target
      edge supplied =
    let
      val operation = case resolution of NONE => "realize"
        | SOME _ => "realize_resolved"
      fun resolved_node node = case resolution of NONE => node
        | SOME result => SmtReplayResolve.node result node
      fun assignment node = case resolution of NONE => false
        | SOME result => SmtReplayResolve.is_assignment_source result node
      fun resolved node = G.representative graph (resolved_node node)
      val selected = case leaf_index of NONE => NONE
        | SOME _ => SOME (needed_leaves block edge)
      val selected_set = Option.map (fn indices => Redblackset.addList
        (Redblackset.empty Int.compare,indices)) selected
      fun used index = case selected_set of NONE => true
        | SOME indices => Redblackset.member (indices,index)
      val target_name = name block target
      val _ = if resolved_node target = target then () else
        raise ERR operation "assignment changes original target"
      fun validate_source (index,Source node) =
            if not (used index) orelse assignment node orelse
                resolved_node node = node then () else
              raise ERR operation "assignment changes source fact"
        | validate_source (_,ConversionWitness plan) =
            if resolved_node (conversion_source plan) = conversion_source plan
                andalso resolved_node (conversion_target plan) =
                  conversion_target plan then () else
              raise ERR operation "assignment changes closed conversion"
        | validate_source _ = ()
      val _ = case selected of NONE => Vector.app
            (fn leaf => validate_source (~1,leaf)) leaves
        | SOME _ => Vector.appi validate_source leaves

      (* This optional lookup compares only canonical pointer identities.
         The ordinary realization allocates no witness table or vector. *)
      val allowed = ref NONE
      val bucket_count = 4093
      val hint = SmtReplayImport.pointer_bucket 4 bucket_count
      fun source_table () = case !allowed of SOME table => table
        | NONE =>
          let
            val table = Array.array (bucket_count,[])
            fun insert (Source node) =
                  if assignment node orelse
                      (Option.isSome selected
                       andalso resolved_node node <> node) then ()
                  else
                  let val term = G.representative graph node
                      val bucket = hint term
                  in Array.update (table,bucket,
                    term :: Array.sub (table,bucket)) end
              | insert _ = ()
            val _ = Vector.app insert leaves
            val _ = allowed := SOME table
          in table end
      fun permitted hypothesis = List.exists
        (fn source => Portable.pointer_eq (source,hypothesis))
        (Array.sub (source_table (),hint hypothesis))
      fun check_witness node proof =
        if Portable.pointer_eq
            (Thm.concl proof,G.representative graph node) andalso
            clean proof andalso List.all permitted (Thm.hyp proof) andalso
            (not (Option.isSome selected) orelse List.null (Thm.hyp proof))
        then proof else raise ERR operation
          "cross-block witness has invalid endpoint, hypotheses or tags"
      val witnesses = Option.map (fn supply => Vector.mapi
        (fn (index,Source node) =>
              if not (used index) orelse assignment node then NONE
              else Option.map (check_witness node) (supply (index,node))
          | (_,_) => NONE) leaves) supplied

      val proof = theorem block edge
      val _ = if Term.aconv (Thm.concl proof) target_name then ()
        else raise ERR operation "incorrect compact endpoint"
      val indices = Option.getOpt (selected,[])
      val active_leaves = case selected of NONE => leaves
        | SOME _ => Vector.fromList
            (List.map (fn index => Vector.sub (leaves,index)) indices)
      val substitution = Redblackmap.foldl
        (fn (_, (node,variable), list) =>
          {redex = variable,residue = resolved node} :: list) [] nodes
      val _ = SmtReplayTermBridge.prepare_schema_substitution
        1 proof substitution
      val compact = assemble_internal block edge
      val active_tree = #tree compact
      val law = #law compact
      val instantiated = SmtReplayRuleObservation.INST substitution law
      val (antecedent,_) = boolSyntax.dest_imp (Thm.concl instantiated)
      val actual_leaves = Vector.fromList
        (project active_tree (SmtReplayRuleObservation.ASSUME antecedent))
      fun discharge (position,(index,Source node)) =
            if assignment node then
              let
                val equality = Thm.concl (Vector.sub (actual_leaves,position))
              in SmtReplayRuleObservation.REFL (boolSyntax.lhs equality) end
            else
              (case Option.map
                   (fn proofs => Vector.sub (proofs,index)) witnesses of
                 SOME (SOME proof) => proof
               | _ => SmtReplayRuleObservation.ASSUME
                   (G.representative graph node))
        | discharge (_,(_,ConversionWitness plan)) = conversion_proof plan
        | discharge (position,(_,Definition _)) =
            let val (left,right) = boolSyntax.dest_eq
              (Thm.concl (Vector.sub (actual_leaves,position))) in
              (* Applications retain the corresponding immediate children;
                 constant aliases have identical endpoints. This is not a
                 comparison of independently expanded graph residues. *)
              SmtReplayTermBridge.nodewise_equality left right
            end
      fun exact_witness (position,proof) =
        let val expected = Thm.concl (Vector.sub (actual_leaves,position))
        in if Portable.pointer_eq (Thm.concl proof,expected) then proof
           else SmtReplayRuleObservation.EQ_MP
             (SmtReplayTermBridge.nodewise_equality
               (Thm.concl proof) expected) proof
        end
      val actual_witnesses = Vector.mapi exact_witness
        (case selected of NONE => Vector.mapi
          (fn (index,leaf) => discharge (index,(index,leaf))) leaves
        | SOME _ => Vector.mapi discharge (Vector.fromList
            (ListPair.zip (indices,Vector.foldr
              (fn (leaf,rest) => leaf :: rest) [] active_leaves))))
      val result = SmtReplayRuleObservation.MP instantiated
        (tree_proof actual_witnesses active_tree)
      val _ = retire_block block
    in result end

  fun realize block target edge =
    realize_internal block NONE target edge NONE

  fun realize_with_sources block target edge witnesses =
    realize_internal block NONE target edge (SOME witnesses)
  fun realize_resolved block resolution target edge =
    realize_internal block (SOME resolution) target edge NONE

  fun named_operands nameable target =
    let
      val nodes = SmtPointerTable.new
        {hint=SmtReplayImport.pointer_code 4,initial=31,plateau=4093}
      fun count [] = ()
        | count (term :: pending) =
            if not (Term.is_comb term) then count pending
            else
              case SmtPointerTable.lookup nodes term of
                SOME (references,_) => (references := 2; count pending)
              | NONE =>
                  (SmtPointerTable.insert nodes term (ref 1,ref NONE);
                   count (Term.rator term :: Term.rand term :: pending))
      val () = count [target]
      val substitutions = ref []
      fun name term =
        if not (Term.is_comb term) then term
        else
          case SmtPointerTable.lookup nodes term of
            NONE => raise ERR "named_operands" "uncounted application"
          | SOME (_,ref (SOME result)) => result
          | SOME (references,saved) =>
              let
                val result =
                  if !references > 1 andalso nameable term then
                    let val variable = Term.genvar (Term.type_of term) in
                      substitutions := {redex=variable,residue=term} ::
                        !substitutions;
                      variable
                    end
                  else
                    let
                      val (operator,operand) = Term.dest_comb term
                      val operator' = name operator
                      val operand' = name operand
                    in
                      if Portable.pointer_eq (operator,operator') andalso
                         Portable.pointer_eq (operand,operand') then term
                      else Term.mk_comb (operator',operand')
                    end
              in saved := SOME result; result end
      val goal = name target
    in
      case !substitutions of [] => NONE
      | restore => SOME (goal,restore)
    end

end
