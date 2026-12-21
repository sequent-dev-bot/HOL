structure SmtLib_RangeFacts :> SmtLib_RangeFacts =
struct
  structure F = SmtLib_OutputFragments

  datatype ('term, 'doc) frame =
      Binders of ('term * string * string) list
    | Let of ('term * string * 'term * 'doc) list
    | Local of 'term list

  datatype ('term, 'doc) annotation =
      Count of 'term
    | Coercion of {operand : 'term, symbol : string, domain : string}
    | Scope of ('term, 'doc) frame

  datatype attachment = Attachment of (Term.term, attachment F.doc) annotation
  type doc = attachment SmtLib_OutputFragments.doc
  type scope = (Term.term, doc) frame list
  datatype observation =
      SignedCount of Term.term * doc * scope
    | OpaqueCast of (string * string) * Term.term * doc * scope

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

  fun observations doc =
    let
      val found = ref []
      fun enter (Attachment mark, doc, scope) =
        case mark of
          Count operand =>
            (found := SignedCount (operand, doc, scope) :: !found; scope)
        | Coercion {operand,symbol,domain} =>
            (found := OpaqueCast ((symbol,domain), operand, doc, scope)
              :: !found;
             scope)
        | Scope frame => frame :: scope
      val () = F.visit_annotations enter [] doc
    in List.rev (!found) end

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
                       if List.all (fn (var,_,sort) =>
                         matches_sort (var,sort)) used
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
                  if List.exists needed vars then NONE
                  else close outer (thm, wire)
            end
    in close scope (Thm.SPEC operand int_pos, lower_bound doc) end

  fun assertions (operations as {forall,...}) {kept,other} =
    let
      val group_compare = Lib.pair_compare (String.compare, String.compare)
      val universal = Thm.concl int_pos
      fun group (OpaqueCast (key,_,_,_), groups) = Redblackset.add (groups,key)
        | group (_, groups) = groups
      fun cover ((source,_,uses), groups) =
        if Term.aconv source universal then List.foldl group groups uses
        else groups
      val covered = List.foldl cover (Redblackset.empty group_compare) kept
      val uses = List.concat (List.map #3 kept) @ other
      val captured = List.foldl
        (fn (use as OpaqueCast (_,operand,_,scope),groups) =>
              if captures operand scope then group (use,groups) else groups
          | (_,groups) => groups) (Redblackset.empty group_compare) uses
      fun initial ((source,wire,_), (sources,wires,groups,facts)) =
        (HOLset.add (sources,source), Redblackset.add (wires,wire),
         groups,facts)
      fun add (thm,wire) (sources,wires,groups,facts) =
        let val source = Thm.concl thm in
          if HOLset.member (sources,source) orelse
             Redblackset.member (wires,wire)
          then (sources,wires,groups,facts)
          else (HOLset.add (sources,source), Redblackset.add (wires,wire),
                groups,(thm,wire) :: facts)
        end
      fun emit (SignedCount (operand,doc,scope), state) =
            (case close_count operations (operand,doc,scope) of
               SOME fact => add fact state
             | NONE => state)
        | emit (OpaqueCast (key as (symbol,domain),operand,doc,_),
                state as (sources,wires,groups,facts)) =
            if Redblackset.member (groups,key) then state
            else if Redblackset.member (captured,key) then
              let val binder = "range_n"
              in
                add (int_pos, forall ["(" ^ binder ^ " " ^ domain ^ ")"]
                  ("(<= 0 (" ^ symbol ^ " " ^ binder ^ "))"))
                  (sources,wires,Redblackset.add (groups,key),facts)
              end
            else add (Thm.SPEC operand int_pos, lower_bound doc) state
      val (_,_,_,facts) = List.foldl emit
        (List.foldl initial
          (Term.empty_tmset,Redblackset.empty String.compare,covered,[]) kept)
        uses
    in List.rev facts end
end
