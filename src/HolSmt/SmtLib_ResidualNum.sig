(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtLib_ResidualNum =
sig
  (* Prove integer-image equalities for arithmetic in opaque arguments.
     The emitter closes LET bindings and retains only sort-preserving binders
     in the inputs. Signed bag counts have a separate range-assertion path. *)
  val for_query :
    {preserve_bound_arith : bool,
     include_ranges : bool,
     bag_count : Term.term -> bool,
     string_to_smt : Conv.conv} ->
    {assumptions : Term.term list,
     arguments : SmtLib_RangeFacts.argument list,
     casts : Term.term HOLset.set,
     lengths : Term.term HOLset.set} -> Thm.thm list
end
