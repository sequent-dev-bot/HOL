(* Copyright (c) 2026 The HOL4 contributors. *)

structure CPC_Concat :> CPC_Concat =
struct
  val ERR = Feedback.mk_HOL_ERR "CPC_Concat"

  type carrier =
    {string : bool, operator : Term.term,
     dest : Term.term -> Term.term * Term.term,
     mk : Term.term * Term.term -> Term.term,
     assoc : Thm.thm, empty : Term.term,
     nil_left : Thm.thm, nil_right : Thm.thm}

  fun carrier ty =
    case Type.dest_thy_type ty of
      {Thy = "smtstring", Tyop = "smtstr", Args = []} =>
        let
          val operator = Term.prim_mk_const
            {Thy = "smtstring", Name = "smtstr_concat"}
          fun dest tm =
            case boolSyntax.strip_comb tm of
              (head, [left, right]) =>
                if Term.same_const head operator then (left, right)
                else raise ERR "dest" "expected String concatenation"
            | _ => raise ERR "dest" "expected String concatenation"
        in
          {string = true, operator = operator, dest = dest,
           mk = fn (left, right) =>
             Term.list_mk_comb (operator, [left, right]),
           assoc = smtstringTheory.smtstr_concat_assoc,
           empty = Term.mk_comb (Term.prim_mk_const
             {Thy = "smtstring", Name = "SmtStr"},
             listSyntax.mk_nil numSyntax.num),
           nil_left = smtstringTheory.smtstr_concat_nil_left,
           nil_right = smtstringTheory.smtstr_concat_nil_right}
        end
    | _ =>
        let
          val empty = listSyntax.mk_nil (listSyntax.dest_list_type ty)
          val (operator, _) = boolSyntax.strip_comb
            (listSyntax.mk_append (empty, empty))
        in
          {string = false, operator = operator, dest = listSyntax.dest_append,
           mk = listSyntax.mk_append,
           assoc = Thm.SYM (Drule.SPEC_ALL listTheory.APPEND_ASSOC),
           empty = empty, nil_left = Thm.CONJUNCT1 listTheory.APPEND,
           nil_right = listTheory.APPEND_NIL}
        end

  fun binary_congruence operator left right =
    Thm.MK_COMB (Thm.MK_COMB (Thm.REFL operator, left), right)
  (* Expose only the selected edge of an outer associative spine.  The
     selected term is an explicit stopping point, even when it is itself
     headed by the same operator, so opaque nested operands are never
     rewritten. *)
  fun outer_edge_decomposition
      ({operator, dest, mk, assoc, empty, nil_left, nil_right, ...} : carrier)
      from_end whole selected =
    let
      fun root_rewrite label theorem term =
        Conv.REWR_CONV theorem term
        handle Feedback.HOL_ERR holerr => raise ERR "string"
          ("outer concat " ^ label ^ " failed on " ^
           Library.term_to_string term ^ ": " ^
           Feedback.message_of holerr)
      fun descend term =
        if Term.aconv term selected then
          if from_end then
            let
              val theorem = root_rewrite "left identity" nil_left
                (mk (empty, selected))
            in
              {theorem = Thm.SYM theorem, other = empty}
            end
          else
            let
              val theorem = root_rewrite "right identity" nil_right
                (mk (selected, empty))
            in
              {theorem = Thm.SYM theorem, other = empty}
            end
        else
          case Lib.total dest term of
            NONE => raise ERR "string"
              "selected term is not on the outer edge"
          | SOME (left, right) =>
              if from_end andalso Term.aconv right selected then
                {theorem = Thm.REFL term, other = left}
              else if not from_end andalso
                      Term.aconv left selected then
                {theorem = Thm.REFL term, other = right}
              else if from_end then
                let
                  val {theorem, other} = descend right
                  val congruence = binary_congruence operator
                    (Thm.REFL left) theorem
                  val reassociate = Thm.SYM
                    (root_rewrite "reverse associativity" assoc
                      (mk (mk (left, other), selected)))
                in
                  {theorem = Thm.TRANS congruence reassociate,
                   other = mk (left, other)}
                end
              else
                let
                  val {theorem, other} = descend left
                  val congruence = binary_congruence operator theorem
                    (Thm.REFL right)
                  val reassociate = root_rewrite "front associativity"
                    assoc
                    (mk (mk (selected, other), right))
                in
                  {theorem = Thm.TRANS congruence reassociate,
                   other = mk (other, right)}
                end
    in
      descend whole
    end
end
