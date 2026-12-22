(* Copyright (c) 2026 The HOL4 contributors. *)

(* Discovery and compact checked normalization of typed replay graphs. *)
structure SmtReplayCanonGraph :> SmtReplayCanonGraph =
struct
  open SmtReplayGraph SmtReplayProof
  structure G = SmtReplayGraph
  structure P = SmtReplayProof
  val ERR = Feedback.mk_HOL_ERR "SmtReplayCanonGraph"

  (* Graph canonicalization discovers syntax and checked small operator
     schemas before freezing. Callers supply their existing admitted
     small-term conversions to obtain those schemas. *)
  datatype graph_template = Operand of G.node
    | Literal of G.node * Term.term
    | Constructor of G.node * graph_template * graph_template
  fun template_node (Operand node) = node
    | template_node (Literal (node,_)) = node
    | template_node (Constructor (node,_,_)) = node
  datatype graph_schema = GraphSchema of
    {left : graph_template, right : graph_template,
     holes : Term.term list, operands : G.node list, theorem : Thm.thm,
     admitted_size : int}
  datatype graph_step = GraphStep of
    {source : G.node, current : G.node, result : G.node,
     children : (G.node * G.node) option,
     schema : graph_schema option,
     conversion : P.closed_conversion option,continuation : G.node option}
  datatype graph_conversion = GraphConversion of
    {source : G.node, result : G.node, equality : G.node,
     steps : (int,graph_step) Redblackmap.dict}
    | SequenceGraphConversion of
      {source : G.node,result : G.node,equality : G.node,
       first : graph_conversion,second : graph_conversion}
    | ApplicationGraphConversion of
      {source : G.node,result : G.node,equality : G.node,
       left : graph_conversion,right : graph_conversion}

  fun clean_schema theorem =
    let val (oracles,_) = Tag.dest_tag (Thm.tag theorem) in
      List.all (fn oracle => oracle = "DISK_THM") oracles andalso
      List.null (Tag.axioms_of (Thm.tag theorem)) end

  fun checked_graph_schema graph scope
      {theorem,holes,operands,template_limit} =
    let
      (* This grammar has no binders. Reject them on the syntax frontier,
         before a count-only opener can execute native range-Type work. *)
      fun size [] count = count
        | size (term :: rest) count =
            if count >= template_limit then
              raise ERR "checked_graph_schema" "expanded operator schema"
            else if Term.is_comb term then
              let val (operator,operand) = Term.dest_comb term
              in size (operator :: operand :: rest) (count + 1) end
            else if Term.is_abs term then
              raise ERR "checked_graph_schema"
                "binder schema requires a bounded local proof block"
            else size rest (count + 1)
      val admitted_size = size [Thm.concl theorem] 0
      val _ = if List.null (Thm.hyp theorem) andalso clean_schema theorem then
          () else raise ERR "checked_graph_schema"
            "operator schema has assumptions or unexpected tags"
      val (left,right) = Term.dest_eq (Thm.concl theorem)
      val _ = if List.length holes = List.length operands then () else
        raise ERR "checked_graph_schema" "operator schema arity mismatch"
      (* Schema variables are declarations, not lexical references. Two
         distinct holes may intentionally denote the same scoped operand. *)
      val declaration = G.declaration_variable_key graph scope
      val hole_operands = ListPair.zip (holes,operands)
      fun duplicate_hole _ =
        raise ERR "checked_graph_schema" "duplicate typed schema hole"
      val hole_index = List.foldl (fn ((hole,node),index) =>
        let
          val _ = if Term.is_var hole then () else
            raise ERR "checked_graph_schema" "non-variable schema hole"
          val identity = declaration hole
        in
          Redblackmap.insertWith duplicate_hole (index,identity,node)
        end) (Redblackmap.mkDict
          (Lib.pair_compare (String.compare,Int.compare))) hole_operands
      val _ = G.reserve_schema_holes graph hole_operands
      fun tree term =
        if Term.is_var term then
          (case Redblackmap.peek (hole_index,declaration term) of
             SOME node => Operand node
           | NONE => raise ERR "checked_graph_schema"
               "unowned schema variable")
        else if Term.is_const term then
          Literal (G.constant graph scope term,term)
        else if Term.is_comb term then
          let
            val (operator,operand) = Term.dest_comb term
            val left = tree operator and right = tree operand
            val node = G.application graph scope
              (template_node left,template_node right)
          in Constructor (node,left,right) end
        else raise ERR "checked_graph_schema"
          "binder schema requires a bounded local proof block"
      val left_tree = tree left
      val right_tree = tree right
      val _ = ListPair.appEq (fn (hole,node) =>
        ignore (G.resolve_reference graph scope hole node)) (holes,operands)
      (* The typed graph constructors check every application and hole.
         Do not reconstruct the same recipe through the ordinary backend:
         its native Type.compare can unfold a huge annotation on a tiny
         schema. Owned IDs validate syntax, never prove the schema law. *)
    in GraphSchema {left = left_tree,right = right_tree,
      holes = holes,operands = operands,theorem = theorem,
      admitted_size = admitted_size} end

  (* This fast realization is intentionally restricted to fixed Boolean
     annotations. Hard Types and multi-step recipes keep the existing
     compact assembly and annotation-sharing boundary. The checked closed
     declaration itself is the complete compact proof: no definition for
     an unchanged hole's interior is a premise of that proof. *)
  fun realize_boolean_root_schema graph scope
      (GraphConversion {source,result,steps,...}) =
    let
      fun key ty = #2 (G.declaration_variable_key graph scope
        (Term.genvar ty))
      val boolean = key Type.bool
      fun arrows 0 = Type.bool
        | arrows n = Type.--> (Type.bool,arrows (n-1))
      val grammar = List.tabulate (4,key o arrows)
      fun bounded (Operand node) = G.type_id graph node = boolean
        | bounded (Literal (node,_)) =
            List.exists (fn id => id = G.type_id graph node) grammar
        | bounded (Constructor (node,left,right)) =
            List.exists (fn id => id = G.type_id graph node)
              grammar andalso bounded left andalso bounded right
    in case Redblackmap.peek (steps,G.node_id source) of
      SOME (GraphStep {current,continuation = NONE,
        schema = SOME (GraphSchema {left,right,holes,operands,theorem,
                                   admitted_size}),...}) =>
        if current = source andalso template_node left = source andalso
            template_node right = result andalso
            List.length holes <= admitted_size andalso
            List.all (fn node => G.type_id graph node = boolean)
              operands andalso
            bounded left andalso bounded right then
          let
            val substitution = ListPair.mapEq (fn (hole,node) =>
              {redex = hole,residue = G.representative graph node})
              (holes,operands)
            (* Every redex/residue has Boolean Type and every declaration
               annotation is in the fixed grammar above. INST needs no
               hard-Type sharing/preparation of expanded operand interiors. *)
          in SOME (SmtReplayRuleObservation.INST substitution theorem) end
        else NONE
    | _ => NONE end
    | realize_boolean_root_schema _ _ _ = NONE

  fun realize_typed_root_schema graph type_limit
      (GraphConversion {source,result,steps,...}) =
    let
      val remaining = ref type_limit
      exception LargeType
      fun visit_type ty =
        if !remaining <= 0 then raise LargeType
        else (remaining := !remaining-1;
          if Type.is_vartype ty then ()
          else List.app visit_type (#2 (Type.dest_type ty)))
      fun term tm =
        (visit_type (Term.type_of tm);
         if Term.is_comb tm then
           let val (f,x) = Term.dest_comb tm in term f; term x end
         else ())
    in (case Redblackmap.peek (steps,G.node_id source) of
        SOME (GraphStep {current,continuation=NONE,
          schema=SOME (GraphSchema {left,right,holes,operands,theorem,
                                    admitted_size}),...}) =>
          if current=source andalso template_node left=source andalso
              template_node right=result then
            let
              val _ = List.app (fn node => visit_type (G.type_of graph node))
                operands
              val _ = term (Thm.concl theorem)
              val substitution = ListPair.mapEq (fn (hole,node) =>
                {redex=hole,residue=G.representative graph node})
                (holes,operands)
            in SOME (SmtReplayRuleObservation.INST substitution theorem) end
          else NONE
      | _ => NONE) handle LargeType => NONE
    end
    | realize_typed_root_schema _ _ _ = NONE

  fun graph_schema_source (GraphSchema {left,...}) = template_node left
  fun graph_schema_result (GraphSchema {right,...}) = template_node right

  fun equality_node graph scope source target =
    let
      val _ = if G.type_id graph source = G.type_id graph target then () else
        raise ERR "recipe" "different typed endpoints"
      val marker = Term.genvar (G.type_of graph source)
      val head = Term.rator (Term.rator (boolSyntax.mk_eq (marker,marker)))
      val partial = G.application graph scope
        (G.constant graph scope head,source)
    in G.application graph scope (partial,target) end

  fun graph_conversion_internal graph scope revisit propose
      propose_conversion pre_propose source =
    let
      val steps = ref (Redblackmap.mkDict Int.compare)
      val active = ref (Redblackset.empty Int.compare)
      fun normalize node =
        case Redblackmap.peek (!steps,G.node_id node) of
          SOME (GraphStep {result,...}) => result
        | NONE =>
          let
            val _ = if Redblackset.member (!active,G.node_id node) then
                raise ERR "graph_conversion" "cyclic checked rewrite expansion"
              else active := Redblackset.add (!active,G.node_id node)
            val early = pre_propose node
            val (current,children) = if Option.isSome early then (node,NONE)
              else case G.view graph node of
                G.Application (operator,operand) =>
                  let val left = normalize operator
                      val right = normalize operand
                  in (G.application graph scope (left,right),
                      SOME (operator,operand)) end
              | _ => (node,NONE)
            val conversion = if Option.isSome early then NONE
              else propose_conversion current
            val schema = case early of SOME schema => SOME schema
              | NONE => (case conversion of
                  NONE => propose current | _ => NONE)
            val next = case conversion of SOME plan =>
                if P.conversion_source plan = current then
                  P.conversion_target plan else
                  raise ERR "graph_conversion" "wrong typed leaf endpoint"
              | NONE => (case schema of NONE => current
              | SOME schema =>
                if graph_schema_source schema = current then
                  graph_schema_result schema
                else raise ERR "graph_conversion"
                  "wrong checked schema endpoint")
            val continuation = if revisit andalso next <> current then
                SOME next else NONE
            val result = case continuation of NONE => next
              | SOME next => normalize next
            val step = GraphStep {source = node,current = current,
              result = result,children = children,schema = schema,
              conversion = conversion,
              continuation = continuation}
            val _ = steps := Redblackmap.insert (!steps,G.node_id node,step)
            val _ = active := Redblackset.delete (!active,G.node_id node)
          in result end
      val result = normalize source
      val equality = equality_node graph scope source result
    in GraphConversion
      {source = source,result = result,equality = equality,steps = !steps}
    end

  fun graph_conversion graph scope revisit propose source =
    graph_conversion_internal graph scope revisit propose
      (fn _ => NONE) (fn _ => NONE) source

  fun graph_conversion_with_schema_leaves graph scope
      {propose,pre_propose,local_conversion} =
    graph_conversion_internal graph scope true propose
      local_conversion pre_propose

  fun step_conversions steps =
    Redblackmap.foldl
      (fn (_,GraphStep {conversion,...},rest) => case conversion of
          NONE => rest | SOME plan => plan :: rest) []
      steps

  fun graph_source (GraphConversion {source,...}) = source
    | graph_source (SequenceGraphConversion {source,...}) = source
    | graph_source (ApplicationGraphConversion {source,...}) = source
  fun graph_result (GraphConversion {result,...}) = result
    | graph_result (SequenceGraphConversion {result,...}) = result
    | graph_result (ApplicationGraphConversion {result,...}) = result
  fun graph_equality (GraphConversion {equality,...}) = equality
    | graph_equality (SequenceGraphConversion {equality,...}) = equality
    | graph_equality (ApplicationGraphConversion {equality,...}) = equality
  fun step_roots {source,result,equality,steps} =
      equality :: source :: result :: Redblackmap.foldl
        (fn (_,GraphStep {current,schema,conversion,...},roots) =>
          current :: (case conversion of NONE => [] | SOME plan =>
            [P.conversion_source plan,P.conversion_target plan]) @
          (case schema of NONE => roots
            | SOME schema => graph_schema_source schema ::
                graph_schema_result schema :: roots)) [] steps

  (* Identity memoization concerns proof recipes; every call builds its own
     cache and legacy projection order is intact. *)
  fun recipe_nodes conversion =
    let val seen = ref ([] : graph_conversion list)
        fun visit current =
          if List.exists (fn old => Portable.pointer_eq (current,old))
               (!seen) then []
          else (seen := current :: !seen;
            current :: (case current of GraphConversion _ => []
              | SequenceGraphConversion {first,second,...} =>
                  visit first @ visit second
              | ApplicationGraphConversion {left,right,...} =>
                  visit left @ visit right))
    in visit conversion end
  fun graph_conversions conversion =
    List.concat (List.map
      (fn GraphConversion {steps,...} => step_conversions steps
        | _ => []) (recipe_nodes conversion))

  fun graph_roots conversion =
    List.concat (List.map
      (fn GraphConversion fields => step_roots fields
        | current => [graph_equality current,graph_source current,
                      graph_result current])
      (recipe_nodes conversion))

  fun legacy_assemble graph block
      (conversion as GraphConversion {source,equality,steps,...}) =
    let
      val memo = ref (Redblackmap.mkDict Int.compare)
      fun reflexive node = P.checked block (SmtReplayRuleObservation.REFL
        (P.name block node))
      fun trans left right = P.compose block
        (fn [left,right] =>
          SmtReplayRuleObservation.TRANS left
            (SmtReplayTermBridge.exact_left
              (boolSyntax.rhs (Thm.concl left)) right)
          | _ => raise Fail "graph trans premises") [left,right]
      fun expansion (Operand node) = reflexive node
        | expansion (Literal (node,_)) = P.definition block node
        | expansion (Constructor (node,left,right)) =
            let val combined = P.compose block
              (fn [left,right] => SmtReplayRuleObservation.MK_COMB (left,right)
                | _ => raise Fail "graph constructor premises")
              [expansion left,expansion right]
            in trans (P.definition block node) combined end
      fun schema_proof
          (GraphSchema {left,right,holes,operands,theorem,admitted_size}) =
        let
          val substitution = ListPair.mapEq
            (fn (hole,node) => {redex = hole,residue = P.name block node})
            (holes,operands)
          (* The theorem is still a bounded schema; residues are compact
             names. This is not an INST of a realized graph theorem. *)
          val _ = SmtReplayTermBridge.prepare_schema_substitution
            admitted_size theorem substitution
          val instantiated = P.checked block
            (SmtReplayRuleObservation.INST substitution theorem)
          val backwards = P.compose block
            (fn [proof] => SmtReplayRuleObservation.SYM proof
              | _ => raise Fail "graph schema symmetry") [expansion right]
        in trans (expansion left) (trans instantiated backwards) end
      fun assemble node =
        case Redblackmap.peek (!memo,G.node_id node) of SOME edge => edge
        | NONE =>
          let
            val GraphStep
              {current,children,schema,conversion,continuation,...} =
              Redblackmap.find (steps,G.node_id node)
            val initial = case children of NONE => reflexive node
              | SOME (operator,operand) =>
                if current = node then reflexive node else
                let
                  val combined = P.compose block
                    (fn [left,right] => SmtReplayRuleObservation.MK_COMB
                      (left,right)
                      | _ => raise Fail "graph child congruence")
                    [assemble operator,assemble operand]
                  val backwards = P.compose block
                    (fn [proof] => SmtReplayRuleObservation.SYM proof
                      | _ => raise Fail "graph parent symmetry")
                    [P.definition block current]
                in trans (P.definition block node)
                  (trans combined backwards) end
            val oriented = case conversion of SOME plan =>
                trans initial (P.conversion block plan)
              | NONE => (case schema of NONE => initial
                | SOME schema => trans initial (schema_proof schema))
            val result = case continuation of NONE => oriented
              | SOME next => trans oriented (assemble next)
            val _ = memo := Redblackmap.insert (!memo,G.node_id node,result)
          in result end
      val proof = assemble source
      val (operator,right) = case G.view graph equality of
          G.Application pair => pair | _ => raise Fail "graph equality root"
      val (head,left) = case G.view graph operator of
          G.Application pair => pair | _ => raise Fail "graph equality head"
      val actual = P.compose block
        (fn [head,inner,outer] =>
          let
            val inner = SmtReplayRuleObservation.TRANS inner
              (SmtReplayRuleObservation.AP_THM head (P.name block left))
          in SmtReplayRuleObservation.TRANS outer
            (SmtReplayRuleObservation.AP_THM inner (P.name block right)) end
          | _ => raise Fail "graph equality expansion")
        [P.definition block head,P.definition block operator,
         P.definition block equality]
    in P.compose block
      (fn [expansion,proof] => SmtReplayRuleObservation.EQ_MP
        (SmtReplayRuleObservation.SYM expansion) proof
        | _ => raise Fail "graph equality naming") [actual,proof] end
    | legacy_assemble _ _ _ =
        raise ERR "legacy_assemble" "legacy graph conversion required"

  fun assemble_finite_named graph block
      (converted as GraphConversion {source,equality,steps,...}) =
    let
      val memo = ref (Redblackmap.mkDict Int.compare)
      val definitions = ref (Redblackmap.mkDict Int.compare)
      val premises = ref []
      fun theorem edge =
        (premises := edge :: !premises;P.theorem block edge)
      fun definition node =
        case Redblackmap.peek (!definitions,G.node_id node) of
          SOME theorem => theorem
        | NONE =>
            let val theorem = theorem (P.definition block node)
            in definitions := Redblackmap.insert
              (!definitions,G.node_id node,theorem); theorem end
      fun refl node = SmtReplayRuleObservation.REFL (P.name block node)
      val trans = SmtReplayRuleObservation.TRANS
      val sym = SmtReplayRuleObservation.SYM
      val comb = SmtReplayRuleObservation.MK_COMB
      fun expansion (Operand node) = refl node
        | expansion (Literal (node,_)) = definition node
        | expansion (Constructor (node,left,right)) =
            trans (definition node) (comb (expansion left,expansion right))
      fun schema_proof (GraphSchema
          {left,right,holes,operands,theorem,admitted_size}) =
        let
          val substitution = ListPair.mapEq (fn (hole,node) =>
            {redex=hole,residue=P.name block node}) (holes,operands)
          val _ = SmtReplayTermBridge.prepare_schema_substitution
            admitted_size theorem substitution
          val law = SmtReplayRuleObservation.INST substitution theorem
        in trans (expansion left) (trans law (sym (expansion right))) end
      fun assemble node =
        case Redblackmap.peek (!memo,G.node_id node) of SOME theorem => theorem
        | NONE =>
          let
            val GraphStep
              {current,children,schema,conversion,continuation,...} =
              Redblackmap.find (steps,G.node_id node)
            val initial = case children of NONE => refl node
              | SOME (operator,operand) => if current=node then refl node else
                  trans (definition node)
                    (trans (comb (assemble operator,assemble operand))
                      (sym (definition current)))
            val oriented = case conversion of SOME plan =>
                trans initial (theorem (P.conversion block plan))
              | NONE => (case schema of NONE => initial
                | SOME schema => trans initial (schema_proof schema))
            val result = case continuation of NONE => oriented
              | SOME next => trans oriented (assemble next)
            val _ = memo := Redblackmap.insert (!memo,G.node_id node,result)
          in result end
      val proof = assemble source
      val (operator,right) = case G.view graph equality of
          G.Application pair => pair | _ => raise Fail "word equality root"
      val (head,left) = case G.view graph operator of
          G.Application pair => pair | _ => raise Fail "word equality head"
      val inner = trans (definition operator)
        (SmtReplayRuleObservation.AP_THM (definition head) (P.name block left))
      val actual = trans (definition equality)
        (SmtReplayRuleObservation.AP_THM inner (P.name block right))
      val proof = SmtReplayRuleObservation.EQ_MP (sym actual) proof
      (* These are the actual same-block inputs used above, not external
         leaf assumptions. Compose checks the final named Hyp directly and
         records their edges; lifting each Hyp through its own projection
         would repeat a proof already held by this block. *)
    in P.compose block (fn _ => proof) (!premises) end
    | assemble_finite_named _ _ _ =
        raise ERR "graph_assemble_named" "not a finite named conversion"

  fun graph_schema_leaf graph scope
      (schema as GraphSchema {left,right,...}) =
    let
      val source = template_node left val target = template_node right
      val equality = equality_node graph scope source target
      (* Exact checked schema metadata; no ordinary child normalization.
         The existing assembler still prepares/executes its named INST. *)
      val item = GraphStep {source=source,current=source,result=target,
        children=NONE,schema=SOME schema,conversion=NONE,
        continuation=NONE}
    in GraphConversion {source=source,result=target,equality=equality,
      steps=Redblackmap.insert
        (Redblackmap.mkDict Int.compare,G.node_id source,item)} end

  fun graph_identity graph scope =
    graph_conversion graph scope false (Lib.K NONE)

  fun graph_application graph scope {source,left,right} =
    let
        val (f,x) = case G.view graph source of G.Application pair => pair
          | _ => raise ERR "graph_application" "source is not application"
        val _ = if graph_source left = f andalso graph_source right = x
          then () else raise ERR "graph_application" "wrong child recipes"
        val target = G.application graph scope
          (graph_result left,graph_result right)
        val equality = equality_node graph scope source target
    in ApplicationGraphConversion {source = source,result = target,
      equality = equality,left = left,right = right} end

  fun graph_sequence graph scope {first,second} =
    let
        val _ = if graph_result first = graph_source second then () else
          raise ERR "graph_sequence" "nonmatching recipe endpoints"
        val source = graph_source first val target = graph_result second
        val equality = equality_node graph scope source target
    in SequenceGraphConversion {source = source,result = target,
      equality = equality,first = first,second = second} end

  (* Endpoints narrow the search. Distinct recipes with the same endpoints
     still require exact object identity. *)
  fun recipe_key current = G.node_id (graph_equality current)

  fun recipe_memo () =
    let
      val memo = ref (Redblackmap.mkDict Int.compare)
      fun cached current [] = NONE
        | cached current ((old,value)::rest) =
            if Portable.pointer_eq (current,old) then SOME value
            else cached current rest
      fun apply current fresh =
        let val key = recipe_key current
            val entries = Option.getOpt (Redblackmap.peek (!memo,key),[])
        in case cached current entries of
            SOME value => value
          | NONE =>
              let val value = fresh current
                  val _ = memo := Redblackmap.update (!memo,key,fn saved =>
                    (current,value) :: Option.getOpt (saved,[]))
              in value end
        end
    in apply end

  fun graph_assemble graph block (conversion as GraphConversion _) =
        legacy_assemble graph block conversion
    | graph_assemble graph block conversion =
    let val memo = recipe_memo ()
        fun trans a b = P.compose block
              (fn [a,b] => SmtReplayRuleObservation.TRANS a b
                | _ => raise Fail "recipe TRANS premises") [a,b]
        fun named_equality converted proof =
          let val equality = graph_equality converted
              val (partial,right) = case G.view graph equality of
                  G.Application pair => pair
                | _ => raise Fail "recipe equality application"
              val (head,left) = case G.view graph partial of
                  G.Application pair => pair
                | _ => raise Fail "recipe equality head"
              val expansion = P.compose block
                (fn [head,inner,outer] =>
                  let val inner = SmtReplayRuleObservation.TRANS inner
                        (SmtReplayRuleObservation.AP_THM head (P.name block
                          left))
                  in SmtReplayRuleObservation.TRANS outer
                    (SmtReplayRuleObservation.AP_THM inner (P.name block
                      right)) end
                  | _ => raise Fail "recipe equality expansion")
                [P.definition block head,P.definition block partial,
                 P.definition block equality]
          in P.compose block
            (fn [expansion,proof] =>
              SmtReplayRuleObservation.EQ_MP (SmtReplayRuleObservation.SYM
                expansion) proof
              | _ => raise Fail "recipe equality naming") [expansion,proof] end
        fun opened converted =
          P.compose block
            (fn [proof,constructor] => SmtReplayRuleObservation.EQ_MP
              constructor proof
              | _ => raise Fail "recipe named equality")
            [assemble converted,P.constructor block (graph_equality converted)]
        and assemble converted = memo converted assemble_fresh
        and assemble_fresh (converted as GraphConversion _) =
              legacy_assemble graph block converted
          | assemble_fresh (converted as SequenceGraphConversion
            {first,second,...}) =
              named_equality converted (trans (opened first) (opened second))
          | assemble_fresh (converted as ApplicationGraphConversion
              {source,result,equality,left,right,...}) =
              let val combined = P.compose block
                    (fn [a,b] => SmtReplayRuleObservation.MK_COMB (a,b)
                      | _ => raise Fail "recipe application premises")
                    [opened left,opened right]
                  val backwards = P.compose block
                    (fn [proof] => SmtReplayRuleObservation.SYM proof
                      | _ => raise Fail "recipe parent symmetry")
                    [P.definition block result]
              in named_equality converted (trans (P.definition block source)
                (trans combined backwards)) end
    in assemble conversion end

  fun graph_assemble_named graph block (converted as GraphConversion _) =
        assemble_finite_named graph block converted
    | graph_assemble_named graph block converted =
        graph_assemble graph block converted

end
