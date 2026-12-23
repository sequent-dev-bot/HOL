(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtLib_CollectionMarkers :> SmtLib_CollectionMarkers =
struct
  datatype role = Membership | UnaryObservation | Insert | Delete | Update
                | BinaryConstruction | UnaryConstruction | Inclusion
                | Literal | Equality of {seed : bool} | Other

  type operations =
    {special_children : Term.term -> Term.term list,
     dest_let : Term.term -> (Term.term * Term.term) list * Term.term,
     is_collection_type : Term.term -> bool,
     classify : Term.term * Term.term -> role}

  fun collect ({special_children,dest_let,is_collection_type,classify}
               : operations) {propagate_bindings, visit_prefix} =
    let
      fun member tm = List.exists (Term.aconv tm)
      fun add tm terms =
        if is_collection_type tm andalso not (member tm terms) then tm :: terms
        else terms
      fun mark term terms =
        case Lib.total boolSyntax.dest_cond term of
          SOME (_, left, right) => mark right (mark left (add term terms))
        | NONE => add term terms
      fun mark_application term rator rands terms =
        case (classify (term, rator), rands) of
          (Membership, [_, collection]) => mark collection terms
        | (UnaryObservation, [collection]) => mark collection terms
        | (Insert, [_, collection]) => mark term (mark collection terms)
        | (Delete, [collection, _]) => mark term (mark collection terms)
        | (BinaryConstruction, [left, right]) =>
            mark term (mark left (mark right terms))
        | (UnaryConstruction, [collection]) =>
            mark term (mark collection terms)
        | (Inclusion, [left, right]) => mark left (mark right terms)
        | (Literal, _) => add term terms
        | (Equality {seed = true}, [left, right]) =>
            if is_collection_type left andalso is_collection_type right then
              mark left (mark right terms)
            else terms
        | _ => terms
      fun prefixes term acc =
        if Term.is_comb term then
          let val head = Term.rator term in prefixes head (head :: acc) end
        else acc
      fun walk term terms =
        let
          val (rator, rands) = boolSyntax.strip_comb term
          val terms =
            (List.foldl (fn (child, acc) => walk child acc) terms
               (special_children term)
             handle Feedback.HOL_ERR _ =>
               List.foldl (fn (arg, acc) => walk arg acc) terms rands)
          val terms =
            if propagate_bindings then
              (let val (bindings,_) = dest_let term
               in List.foldl (fn ((variable, value), acc) =>
                 if member variable acc then mark value acc
                 else acc) terms bindings end
               handle Feedback.HOL_ERR _ => terms)
            else terms
          (* Walking each prefix would walk its arguments again, so that
             applications nested in their first argument took arity^depth
             walks.  Walk the head once and mark each partial application
             from its own arguments, which were walked above. *)
          val terms =
            if visit_prefix then
              (case prefixes term [] of
                 [] => terms
               | head :: partials =>
                   let
                     (* Only unary and binary marker arguments are inspected. *)
                     fun prefix_arguments count =
                       if count <= 2 then List.take (rands, count) else rands
                   in
                     #2 (List.foldl (fn (partial, (count, acc)) =>
                       (count + 1, mark_application partial rator
                          (prefix_arguments count) acc))
                       (1, walk head terms) partials)
                   end)
            else terms
        in
          mark_application term rator rands terms
        end
    in walk end

  fun closure_groups share_symbol inventory =
    let
      val compare = Lib.pair_compare (Term.compare, Int.compare)
      fun insert key term groups =
        Redblackmap.insertWith (fn (previous,_) => term :: previous)
          (groups,key,[term])
      fun applications (term,(arguments,results)) =
        let val (head,args) = boolSyntax.strip_comb term
            fun argument (arg,(index,groups)) =
              (index + 1,insert (head,index) arg groups)
        in if share_symbol head then
          (#2 (List.foldl argument (0,arguments) args),
           insert (head,List.length args) term results)
        else (arguments,results) end
    in List.foldl applications
      (Redblackmap.mkDict compare,Redblackmap.mkDict compare) inventory end

  fun propagate ({classify,dest_let,...} : operations) (term,terms) =
    let
      val terms = case Lib.total boolSyntax.dest_cond term of
          SOME (_,left,right) => [term,left,right] :: terms
        | NONE => terms
      val (head,args) = boolSyntax.strip_comb term
      val terms = case (classify (term,head),args) of
          (Equality _, [left,right]) => [left,right] :: terms
        | (Update, [_,_,base]) => [term,base] :: terms
        | _ => terms
    in
      (let val (bindings,body) = dest_let term
       in List.foldl (fn ((variable,value),acc) =>
         [variable,value] :: acc) ([term,body] :: terms)
           bindings end
       handle Feedback.HOL_ERR _ => terms)
    end

  fun parameters_for arguments marked =
    Redblackmap.foldl (fn ((head,index),args,acc) =>
      case List.find (fn arg => Redblackset.member (marked,arg)) args of
        SOME arg => (head,index,arg) :: acc | NONE => acc) [] arguments

  fun close_indexed operations share_symbol inventory extra_edges seeds =
    let
      val (arguments,results) = closure_groups share_symbol inventory
      val edges = List.foldl (propagate operations) extra_edges inventory
      fun append (_,nodes,edges) = nodes :: edges
      val edges = Redblackmap.foldl append
        (Redblackmap.foldl append edges arguments) results
      fun collection_edge nodes =
        case List.filter (#is_collection_type operations) nodes of
          nodes as _ :: _ :: _ => SOME nodes
        | _ => NONE
      val edges = Vector.fromList (List.mapPartial collection_edge
        (List.rev edges))
      val incident = Vector.foldli (fn (index,nodes,table) =>
        List.foldl (fn (node,table) =>
          Redblackmap.insertWith (fn (saved,_) => index :: saved)
            (table,node,[index])) table nodes)
        (Redblackmap.mkDict Term.compare) edges
      val scheduled = Array.array (Vector.length edges,false)
      val pending = Redblackmap.mkDict Int.compare
      fun schedule index (node,(this,next)) =
        List.foldl (fn (edge,(this,next)) =>
          if Array.sub (scheduled,edge) then (this,next)
          else
            (Array.update (scheduled,edge,true);
             if edge > index then (Redblackmap.insert (this,edge,()),next)
             else (this,Redblackmap.insert (next,edge,()))))
          (this,next) (Option.getOpt (Redblackmap.peek (incident,node),[]))
      fun run (terms,marked,this,next) =
        case Redblackmap.firsti this of
          NONE =>
            if Redblackmap.isEmpty next then (terms,marked)
            else run (terms,marked,next,pending)
        | SOME (edge,()) =>
          let
            fun add (node,(terms,marked,this,next)) =
              if Redblackset.member (marked,node) then
                (terms,marked,this,next)
              else
                let val (this,next) = schedule edge (node,(this,next))
                in (node::terms,Redblackset.add (marked,node),this,next) end
          in run (List.foldl add
            (terms,marked,#1 (Redblackmap.remove (this,edge)),next)
            (Vector.sub (edges,edge))) end
      (* A newly marked node wakes later edges in this pass. Earlier edges
         wait until the next pass, as in the original ordered scan. *)
      val (this,next) = List.foldl (schedule ~1) (pending,pending) seeds
      val (terms,marked) = run (seeds,
        Redblackset.addList (Redblackset.empty Term.compare,seeds),
        this,next)
    in
      (terms,parameters_for arguments marked)
    end
end
