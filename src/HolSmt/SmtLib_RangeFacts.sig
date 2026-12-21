signature SmtLib_RangeFacts =
sig
  datatype ('term, 'doc) frame =
      Binders of ('term * string * string) list
    | Let of ('term * string * 'term * 'doc) list
    | Local of 'term list

  datatype ('term, 'doc) annotation =
      Count of 'term
    | Coercion of {operand : 'term, symbol : string, domain : string}
    | Scope of ('term, 'doc) frame

  type doc
  type observation

  val text : string -> doc
  val concat : doc list -> doc
  val join : string -> doc list -> doc
  val render : doc -> string
  val annotate : (Term.term, doc) annotation -> doc -> doc
  val observations : doc -> observation list

  val assertions :
    {matches_sort : Term.term * string -> bool,
     forall : string list -> string -> string} ->
    {kept : (Term.term * string * observation list) list,
     other : observation list} -> (Thm.thm * string) list
end
