structure SmtLib_RangeFacts :> SmtLib_RangeFacts =
struct
  structure F = SmtLib_OutputFragments

  datatype ('term, 'doc) frame =
      Binders of ('term * string * string) list
    | Let of ('term * string * 'term * 'doc) list
    | Local of 'term list

  datatype ('term, 'doc) annotation =
      Count of 'term
    | NaturalCountView
    | Coercion of {operand : 'term option, symbol : string, domain : string,
                   apply : string -> 'doc}
    | OpaqueArguments of 'term * ('term * 'doc) list
    | LengthView of 'term
    | Scope of ('term, 'doc) frame

  datatype attachment = Attachment of (Term.term, attachment F.doc) annotation
  type doc = attachment SmtLib_OutputFragments.doc
  type scope = (Term.term, doc) frame list
  type argument = {source : Term.term, bound : Term.term list,
                   casts : unit -> (Term.term * Term.term list) list}
  datatype observation =
      SignedCount of Term.term * doc * scope
    | NaturalView
    | OpaqueCast of (string * string) * Term.term option * doc * scope *
                    (string -> doc)
    | Arguments of Term.term * (Term.term * doc) list * scope
    | Length of Term.term * scope

  val text = F.text
  val concat = F.concat
  val join = F.join
  fun annotate value doc =
    case value of
      Scope _ =>
        if F.has_annotations doc then F.annotate (Attachment value) doc else doc
    | _ => F.annotate (Attachment value) doc

  fun render doc =
    let
      val chunks = ref []
      val () = F.render (fn chunk => chunks := chunk :: !chunks) doc
    in String.concat (List.rev (!chunks)) end

  fun observations_in initial doc =
    let
      val found = ref []
      fun enter (Attachment mark, doc, scope) =
        case mark of
          Count operand =>
            (found := SignedCount (operand, doc, scope) :: !found; scope)
        | NaturalCountView => (found := NaturalView :: !found; scope)
        | Coercion {operand,symbol,domain,apply} =>
            (found := OpaqueCast ((symbol,domain), operand, doc, scope, apply) :: !found;
             scope)
        | OpaqueArguments (head,arguments) =>
            (found := Arguments (head,arguments,scope) :: !found; scope)
        | LengthView source => (found := Length (source,scope) :: !found; scope)
        | Scope frame => frame :: scope
      val () = F.visit_annotations enter initial doc
    in List.rev (!found) end

  val observations = observations_in []

  fun natural_view_facts observations assumptions =
    if List.exists (fn NaturalView => true | _ => false) observations then
      List.filter (fn th => not (List.exists (Term.aconv (Thm.concl th))
        assumptions)) [integerTheory.NUM_OF_INT, integerTheory.INT_OF_NUM]
    else []

  (* Re-emitting a substituted read can change a function's arity or
     lose the signed sort of a marked array. Even a scalar binding can
     rebuild a bag under a lambda or a partial application. *)
  fun sensitive_binding body (var,rhs) =
    let
      fun bag tm = bagSyntax.is_bag_ty (Term.type_of tm)
      fun shadows tm = Term.is_abs tm andalso Term.aconv var (Term.bvar tm)
      exception Dependent
      fun check tm =
        if bag tm andalso Term.free_in var tm then raise Dependent else ()
      fun depends () =
        (SmtResource.app_dag_with_pruning shadows check body; false)
        handle Dependent => true
    in
      Lib.can Type.dom_rng (Term.type_of var) orelse
      SmtResource.exists_dag bag rhs orelse depends ()
    end

  (* Abstract captured binders as we leave each frame, so an outer LET
     substitutes only free occurrences, including through shadowing. *)
  fun close_source matches_sort scope source =
    let
      fun reopen 0 term bound = SOME (term,List.rev bound)
        | reopen count term bound =
            let val (var,body) = Term.dest_abs term
            in reopen (count - 1) body (var :: bound) end
      fun close [] term count = reopen count term []
        | close (frame :: outer) term count =
            let
              val free = Term.free_vars term
              fun needed var = List.exists (Term.aconv var) free
            in
              case frame of
                Binders bindings =>
                  let val used = List.filter (needed o #1) bindings in
                    if List.all (fn (var,_,sort) => matches_sort (var,sort)) used
                    then close outer (Term.list_mk_abs (List.map #1 used,term))
                      (count + length used)
                    else NONE
                  end
              | Let bindings =>
                  let
                    val used = List.mapPartial (fn (var,_,rhs,_) =>
                      if needed var then SOME (var,rhs) else NONE) bindings
                    (* Ignore the abstractions added by Binders above. *)
                    val body = Lib.funpow count Term.body term
                  in
                    if List.exists (sensitive_binding body) used then NONE
                    else close outer (Term.subst (List.map (fn (var,rhs) =>
                      {redex=var,residue=rhs}) used) term) count
                  end
              | Local vars =>
                  if List.exists needed vars then NONE else close outer term count
            end
    in close scope source 0 end

  fun arithmetic_inputs matches_sort opaque observations =
    let
      fun operand (OpaqueCast (_,SOME source,_,scope,_)) =
            close_source matches_sort scope source
        | operand _ = NONE
      fun argument scope (source,doc) =
        Option.map (fn (source,bound) =>
          {source=source, bound=bound,
           casts=fn () => List.mapPartial operand (observations_in scope doc)})
          (close_source matches_sort scope source)
      fun include_source scope source seen =
        case close_source matches_sort scope source of
          SOME (closed,_) => HOLset.add (seen,closed)
        | NONE => seen
      fun gather (Arguments (head,args,scope), state as (arguments,casts,lengths)) =
            if opaque head then
              (List.revAppend (List.mapPartial (argument scope) args, arguments),
               casts,lengths)
            else state
        | gather (OpaqueCast (_,SOME source,_,scope,_), (args,casts,lengths)) =
            (args,include_source scope source casts,lengths)
        | gather (Length (source,scope), (args,casts,lengths)) =
            (args,casts,include_source scope source lengths)
        | gather (_, state) = state
      val (arguments,casts,lengths) = List.foldl gather
        ([],Term.empty_tmset,Term.empty_tmset) observations
    in {arguments=List.rev arguments,casts=casts,lengths=lengths} end

  val int_pos = integerTheory.INT_POS

  fun captures operand [] = false
    | captures operand scope =
        let
          val free = Term.free_vars operand
          fun uses var = List.exists (Term.aconv var) free
        in
          List.exists (fn Binders bindings => List.exists (uses o #1) bindings
                        | Let bindings => List.exists (uses o #1) bindings
                        | Local vars => List.exists uses vars) scope
        end

  fun lower_bound doc = "(<= 0 " ^ render doc ^ ")"

  fun close_count {matches_sort,forall} (operand, doc, scope) =
    let
      fun close [] result = SOME result
        | close (frame :: outer) (thm, wire) =
            let
              val free = Term.free_vars (Thm.concl thm)
              fun needed var = List.exists (Term.aconv var) free
            in
              case frame of
                Binders bindings =>
                  (case List.filter (needed o #1) bindings of
                     [] => close outer (thm, wire)
                   | used =>
                       if List.all (fn (var,_,sort) => matches_sort (var,sort)) used
                       then close outer
                         (Thm.GENL (List.map #1 used) thm,
                          forall (List.map (fn (_,name,sort) =>
                            "(" ^ name ^ " " ^ sort ^ ")") used) wire)
                       else NONE)
              | Let bindings =>
                  (case List.filter (needed o #1) bindings of
                     [] => close outer (thm, wire)
                   | used =>
                       close outer
                         (Thm.INST (List.map (fn (var,_,rhs,_) =>
                            {redex = var, residue = rhs}) used) thm,
                          "(let (" ^ String.concatWith " "
                            (List.map (fn (_,name,_,rhs) =>
                              "(" ^ name ^ " " ^ render rhs ^ ")") used) ^
                          ") " ^ wire ^ ")"))
              | Local vars =>
                  if List.exists needed vars then NONE else close outer (thm, wire)
            end
    in close scope (Thm.SPEC operand int_pos, lower_bound doc) end

  fun assertions (operations as {forall,...}) {kept,other} =
    let
      val group_compare = Lib.pair_compare (String.compare, String.compare)
      val universal = Thm.concl int_pos
      fun group (OpaqueCast (key,_,_,_,_), groups) = Redblackset.add (groups,key)
        | group (_, groups) = groups
      fun cover ((source,_,uses), groups) =
        if Term.aconv source universal then List.foldl group groups uses
        else groups
      val covered = List.foldl cover (Redblackset.empty group_compare) kept
      val uses = List.concat (List.map #3 kept) @ other
      val captured = List.foldl
        (fn (use as OpaqueCast (_,operand,_,scope,_),groups) =>
              if Option.getOpt (Option.map (fn tm => captures tm scope) operand,
                                true)
              then group (use,groups) else groups
          | (_,groups) => groups) (Redblackset.empty group_compare) uses
      fun initial ((source,wire,_), (sources,wires,groups,facts)) =
        (HOLset.add (sources,source), Redblackset.add (wires,wire), groups,facts)
      fun add same_source (thm,wire) (sources,wires,groups,facts) =
        let val source = Thm.concl thm in
          if (same_source andalso not (Term.aconv source universal) andalso
              HOLset.member (sources,source)) orelse Redblackset.member (wires,wire)
          then (sources,wires,groups,facts)
          else (HOLset.add (sources,source), Redblackset.add (wires,wire),
                groups,(thm,wire) :: facts)
        end
      fun emit (SignedCount (operand,doc,scope), state) =
            (case close_count operations (operand,doc,scope) of
               SOME fact => add false fact state
             | NONE => state)
        | emit (OpaqueCast (key as (_,domain),operand,doc,_,apply),
                state as (sources,wires,groups,facts)) =
            if Redblackset.member (groups,key) then state
            else if Redblackset.member (captured,key) then
              let val binder = "range_n"
              in
                add true (int_pos, forall ["(" ^ binder ^ " " ^ domain ^ ")"]
                  (lower_bound (apply binder)))
                  (sources,wires,Redblackset.add (groups,key),facts)
              end
            else (case operand of
              SOME source => add true (Thm.SPEC source int_pos, lower_bound doc) state
            | NONE => state)
        | emit (_, state) = state
      val (_,_,_,facts) = List.foldl emit
        (List.foldl initial
          (Term.empty_tmset,Redblackset.empty String.compare,covered,[]) kept) uses
    in List.rev facts end
end
