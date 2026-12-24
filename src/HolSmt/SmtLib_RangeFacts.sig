signature SmtLib_RangeFacts =
sig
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

  type argument = {source : Term.term, bound : Term.term list,
                   casts : unit -> (Term.term * Term.term list) list}
  type doc
  type observation

  val text : string -> doc
  val concat : doc list -> doc
  val join : string -> doc list -> doc
  val render : doc -> string
  val annotate : (Term.term, doc) annotation -> doc -> doc
  val observations : doc -> observation list
  val natural_view_facts : observation list -> Term.term list -> Thm.thm list
  val sensitive_binding : Term.term -> Term.term * Term.term -> bool
  val arithmetic_inputs : (Term.term * string -> bool) -> (Term.term -> bool) ->
    observation list ->
    {arguments : argument list, casts : Term.term HOLset.set,
     lengths : Term.term HOLset.set}

  val assertions :
    {matches_sort : Term.term * string -> bool,
     forall : string list -> string -> string} ->
    {kept : (Term.term * string * observation list) list,
     other : observation list} -> (Thm.thm * string) list
end
