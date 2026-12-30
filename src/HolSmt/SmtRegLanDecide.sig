(* Copyright (c) 2026 The HOL4 contributors. *)

(* Equivalence and inclusion of SMT-LIB regular expressions, by Boolean
   reasoning and derivatives. Unsupported relations raise HOL_ERR. *)

signature SmtRegLanDecide =
sig
  include Abbrev

  (* |- reglan_equiv r s *)
  val equiv_prove : term * term -> thm

  (* |- !u. re_lang r u ==> re_lang s u *)
  val subset_prove : term * term -> thm

  (* Prove a conclusion separately in each character interval. The callback
     may use the interval assumption and request an equivalence between the
     derivative by that character and a proposed expression. *)
  val derivative_cases :
    term * term -> (thm -> (term -> thm) -> thm) -> thm

  (* smt_in_re s r = T or F. Literal ends can settle membership of a
     string with an unknown middle. *)
  val member_conv : conv

  (* Show that the residual after reading the literal ends is empty. *)
  val empty_residual_conv : conv
  (* Compare two memberships after consuming their literal ends. *)
  val shifted_equiv : term * term -> thm
  val shifted_implication : thm list -> term -> thm

end
