(* No conversion, Source or invocation permission is issued here. *)
signature SmtLib_NumericStock =
sig
  (* Retain the natural arithmetic bridge when semantic transfer is skipped. *)
  val for_head_preserving_num : bool -> Term.term -> Thm.thm list
  val rewrites : Thm.thm list
  val bag_count_rewrites : Thm.thm list
  val residual_image_rewrites : Thm.thm list
  (* Shared old helper values; initialization occurs once, not per producer. *)
  val INT_EXP_1 : Thm.thm
  val INT_EXP_BASE_1 : Thm.thm
  val INT_EXP_2 : Thm.thm
  val INT_EXP_3 : Thm.thm
end
