(* Expected-type analysis for HOL num terms at the outbound query boundary. *)
signature SmtLib_RawNumAnalysis =
sig
  val collect_terms :
    {is_bag : Term.term -> bool,
     is_integer_coercion : Term.term -> bool,
     is_num_head : Term.term -> bool,
     is_bag_card_head : Term.term -> bool} ->
    Term.term list -> Term.term Redblackset.set
end
