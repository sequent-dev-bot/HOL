(* Collection arguments and results of HOL applications. *)
signature SmtLib_CollectionApplicationAnalysis =
sig
  val computed_applications : (Term.term -> int) -> (Term.term -> bool) ->
    Term.term list -> (Term.term * int * Term.term) list
  val has_bound_application : (Term.term -> int) ->
    {check_marked_results : bool} -> (Term.term -> bool) -> Term.term list ->
    bool

  type contextual_signatures
  val empty_contextual_signatures : contextual_signatures
  val contextual_argument :
    contextual_signatures -> Term.term -> int -> Term.term option
  val contextual_result :
    contextual_signatures -> Term.term -> int -> Term.term option
  val contextual_limits :
    contextual_signatures -> Term.term -> (int * int) option
  val contextual_signatures :
    {is_head : Term.term -> bool, is_collection : Term.term -> bool,
     abstraction_children : Term.term -> Term.term list option,
     skip_term : Term.term -> bool} ->
    Term.term list -> contextual_signatures
end
