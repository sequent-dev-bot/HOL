(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-neutral checked replay support for SMT-LIB Unicode-string lemmas. *)

structure SmtStringProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtStringProve"

  fun profile name f x = Profile.profile_with_exn_name name f x

  (* A String rung declines a goal beyond its node or step budget. *)
  val maximum_nodes = SmtResource.max_bitblast_term_nodes

  fun with_string_budget case_id prove t =
    SmtResource.with_resource_step_time "String" case_id
      (fn target =>
        (SmtResource.check_nodes case_id SmtResource.term_nodes_up_to
           maximum_nodes target;
         prove target)) t

  fun check_string_nodes case_id measure =
    SmtResource.check_nodes case_id measure maximum_nodes

  val string_admission =
    {within=SmtResource.with_resource_step_time "String",
     check=check_string_nodes}

  fun with_string_dag_budget_using {within,check} case_id prove t =
    within case_id (fn target =>
      (check case_id SmtResource.dag_nodes_up_to target; prove target)) t

  fun with_string_dag_budget case_id =
    with_string_dag_budget_using string_admission case_id

  fun string_budget_rung observe bounded recover =
    let
      exception Refused of exn
      val refusal = ref NONE
      fun check case_id measure target =
        check_string_nodes case_id measure target
        handle error as Feedback.HOL_ERR _ => raise Refused error
      fun within case_id prove target =
        case SmtResource.try_resource_step_time "String" case_id prove target of
          SOME result => result
        | NONE =>
            (SmtResource.raise_step_time_limit "String" case_id
               (SmtResource.max_step_time_for "String")
             handle error as Feedback.HOL_ERR _ => raise Refused error)
      fun admitted () =
        bounded {within=within,check=check}
        handle Refused error => (refusal := SOME error; raise error)
      fun budgeted () = SOME (observe admitted ())
        handle error as Feedback.HOL_ERR _ =>
          if Option.isSome (!refusal) then NONE else raise error
      fun unbudgeted () = SOME (observe recover ())
        handle error as Feedback.HOL_ERR _ =>
          raise Option.getOpt (!refusal,error)
    in
      fn SmtResource.Budgeted => budgeted ()
       | SmtResource.Unbudgeted => unbudgeted ()
    end

  (* Keep future first-order string rungs under the shared replay bound. *)
  fun with_metis_limit f =
    SmtResource.with_metis_limit
      (HOLFlags.with_flags [(metisTools.metis_trace, 0)] f)

  fun unsupported theory t =
    raise ERR (theory ^ "_prove")
      ("unsupported th-lemma shape: theory=" ^ theory ^
       "; checked replay is only implemented for Unicode-string proforma, " ^
       "ground evaluation, length/arithmetic, and symbolic " ^
       "concat/prefix/suffix/contains and regex/aut.accept lemmas; " ^
       "conclusion=" ^
       Library.term_to_string t)

  (* `check_seq_type` is a boundary guard for direct users of the String
     prover.  Z3 th-lemma dispatch classifies genuine lists first and sends
     them to SmtSeqProve; this guard therefore cannot hide a native Seq
     failure behind a String-prover fallback. *)
  fun nonstring_seq_error t =
    raise ERR "check_seq_type"
      ("unsupported th-lemma shape: theory=seq; " ^
       "shape=non-string-sequence; dispatch genuine (Seq A) terms through " ^
       "SmtSeqProve; conclusion=" ^ Library.term_to_string t)

  fun smtstring_consts thy names =
    List.map (fn name => Term.prim_mk_const {Thy = thy, Name = name}) names

  (* Rung guards test a term against a whole family of constants.  Comparing
     (theory, name) pairs against a set keeps that to one traversal, rather
     than one traversal per constant, while agreeing with
     'Term.same_const' in ignoring the type instance. *)
  fun const_name_set consts =
    Redblackset.addList
      (Redblackset.empty (Lib.pair_compare (String.compare, String.compare)),
       List.map
         (fn c =>
           let val {Thy, Name, ...} = Term.dest_thy_const c
           in (Thy, Name) end)
         consts)

  fun is_named_const names tm =
    Term.is_const tm andalso
    let val {Thy, Name, ...} = Term.dest_thy_const tm
    in Redblackset.member (names, (Thy, Name)) end

  fun mentions_any names t =
    SmtResource.contains (is_named_const names) t

  fun list_element_type tm =
    let val ty = Term.type_of tm in
      if Type.is_vartype ty then NONE
      else case Type.dest_thy_type ty of
          {Thy = "list", Tyop = "list", Args = [element]} => SOME element
        | _ => NONE
    end

  (* Z3 uses the seq rule for both String and its polymorphic Seq extension.
     The lists inside SmtStr and str_inj represent a single SMT String.
     Stop at these applications so their payloads do not trigger the
     guard for genuine sequences. *)
  fun check_seq_type t =
    let
      (* Probe at depth intervals, and save a completed absence only when
         its descent reached another probe. Short subtrees take bounded
         direct work, and the first such absence allocates the memo. *)
      val interval = 8
      val probes = ref 0w0
      val memo = ref NONE
      fun table () =
        case !memo of SOME saved => saved
        | NONE =>
            let val saved = SmtPointerTable.new
              {hint = SmtReplayImport.pointer_code 6,
               initial = 67, plateau = 4093}
            in memo := SOME saved; saved end
      fun smtstr head =
        Term.is_const head andalso
        (case Term.dest_thy_const head of
           {Thy = "smtstring", Name = "SmtStr", ...} => true
         | {Thy = "smtstring", Name = "str_inj", ...} => true
         | _ => false)
      fun contains_sequence remaining tm =
        if remaining > 0 orelse
           not (Term.is_comb tm orelse Term.is_abs tm) then inspect remaining tm
        else
          let
            val checkpoint = Word.+ (!probes, 0w1)
            val _ = probes := checkpoint
            fun uncached () =
              if inspect interval tm then true
              else
                (if !probes = checkpoint then ()
                 else SmtPointerTable.insert (table ()) tm ();
                 false)
          in
            case !memo of
              NONE => uncached ()
            | SOME absent =>
                (case SmtPointerTable.lookup absent tm of
                   SOME () => false
                 | NONE => uncached ())
          end
      and inspect remaining tm =
        if Term.is_comb tm then
          let
            val (rator, rand) = Term.dest_comb tm
            val next = remaining - 1
          in not (smtstr rator) andalso
             (Option.isSome (list_element_type tm) orelse
              (contains_sequence next rator orelse contains_sequence next rand
               handle Feedback.HOL_ERR _ => false))
          end
        else if Option.isSome (list_element_type tm) then true
        else if Term.is_abs tm then
          (contains_sequence (remaining - 1) (#2 (Term.dest_abs tm))
           handle Feedback.HOL_ERR _ => false)
        else false
    in
      if contains_sequence interval t then nonstring_seq_error t else ()
    end

  (* ':smtstr' is a type definition rather than a datatype, so evaluation
     goes through the representation: 'smtstr_rep_compute' unfolds a
     wellformed literal and 'SmtStr_eq_compute' supplies the equality test
     that a datatype constructor would otherwise have given us.  Both are
     load-bearing here -- without them ground string steps do not reduce. *)
  val ground_eval_thms = [
    smtstringTheory.smtstr_rep_compute,
    smtstringTheory.SmtStr_eq_compute,
    smtstringTheory.smtstr_concat_def,
    smtstringTheory.smtstr_len_def,
    smtstringTheory.smtstr_substr_def,
    smtstringTheory.smtstr_update_def,
    smtstringTheory.smtstr_rev_def,
    smtstringTheory.smtstr_lower_code_def,
    smtstringTheory.smtstr_upper_code_def,
    smtstringTheory.smtstr_to_lower_def,
    smtstringTheory.smtstr_to_upper_def,
    smtstringTheory.smtstr_indexof_re_def,
    smtstringTheory.smtstr_at_def,
    smtstringTheory.smtstr_prefixof_def,
    smtstringTheory.smtstr_suffixof_def,
    smtstringTheory.smtstr_contains_def,
    smtstringTheory.smtstr_indexof_aux_def,
    smtstringTheory.smtstr_indexof_def,
    smtstringTheory.smtstr_lt_def,
    smtstringTheory.smtstr_le_def,
    smtstringTheory.smtstr_char_def,
    smtstringTheory.smt_in_re_deriv,
    smtstringTheory.smtstr_replace_def,
    smtstringTheory.smtstr_replace_all_def,
    smtstringTheory.smtstr_replace_re_def,
    smtstringTheory.smtstr_replace_re_all_def,
    smtstringTheory.smtstr_is_digit_compute,
    smtstringTheory.smtstr_to_code_def,
    smtstringTheory.smtstr_from_code_def,
    smtstringTheory.smtstr_digits_def,
    smtstringTheory.smtstr_to_int_def,
    smtstringTheory.smtstr_from_int_def,
    smtstringz3Theory.seq_unit_def,
    smtstringz3Theory.seq_tail_def,
    smtstringz3Theory.seq_eq_def,
    smtstringz3Theory.seq_nth_i_compute,
    smtstringz3Theory.char_is_digit_def,
    smtstringz3Theory.seq_digit2int_def,
    smtstringz3Theory.seq_digit_def,
    smtstringz3Theory.seq_stoi_def,
    smtstringz3Theory.aut_state_def,
    smtstringz3Theory.aut_accept_compute
  ]

  val ground_eval_compset =
    computeLib.add_thms ground_eval_thms
      (computeLib.copy (computeLib.the_compset()))

  fun ground_eval_conv t =
    computeLib.CBV_CONV ground_eval_compset t

  (* Ground regex replacement can be computed without asking the solver
     to reason about its regex replacement operators. Open operands stay
     in the query, as do terms that the executable equations cannot reduce. *)
  fun ground_regex_replace_conv t =
    let val (head, args) = boolSyntax.strip_comb t in
      case args of
        [_, _, _] =>
          if Term.is_const head andalso
             (case Term.dest_thy_const head of
                {Thy = "smtstring", Name = "smtstr_replace_re", ...} => true
              | {Thy = "smtstring", Name = "smtstr_replace_re_all", ...} =>
                  true
              | _ => false) andalso List.null (Term.free_vars t) then
            Conv.QCHANGED_CONV ground_eval_conv t
            handle Fail _ => raise Conv.UNCHANGED
          else raise Conv.UNCHANGED
      | _ => raise Conv.UNCHANGED
    end

  fun ground_eval_prove t =
    Drule.EQT_ELIM (ground_eval_conv t)
    handle Conv.UNCHANGED =>
      raise ERR "ground_eval_prove"
        "ground evaluation did not change the conclusion"
         | Fail message =>
      raise ERR "ground_eval_prove"
        ("ground evaluation failed: " ^ message)

  (* Evaluates the maximal closed subterms with [evaluate], each distinct one
     once; open terms are not unfolded.  Functions and regular languages are
     left as written, and so are equations between regular languages, which
     evaluation would unfold into automata. *)
  fun evaluate_closed_conv evaluate tm =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun closed tm =
        case SmtPointerTable.probe seen tm of
          SmtPointerTable.Bound result => result
        | SmtPointerTable.Unbound place =>
            let
              val result =
                if Term.is_comb tm then
                  let val (function, argument) = Term.dest_comb tm
                  in closed function andalso closed argument end
                else Term.is_const tm
            in SmtPointerTable.settle seen place tm result; result end
      fun is_reglan tm =
        case Lib.total Type.dest_thy_type (Term.type_of tm) of
          SOME {Thy = "smtstring", Tyop = "reglan", ...} => true
        | _ => false
      fun written tm =
        Lib.can Type.dom_rng (Term.type_of tm) orelse is_reglan tm orelse
        (boolSyntax.is_eq tm andalso is_reglan (boolSyntax.lhs tm))
      fun whole tm =
        if Term.is_comb tm andalso not (written tm) andalso closed tm then
          SOME (SOME (Conv.CHANGED_CONV evaluate tm)
                handle Feedback.HOL_ERR _ => NONE
                     | Conv.UNCHANGED => NONE
                     | Fail _ => NONE)
        else NONE
    in
      case SmtReplayCanon.rewrite_shared
             {whole = whole, node = fn _ => NONE} tm of
        SOME theorem => theorem
      | NONE => raise Conv.UNCHANGED
    end

  val length_arith_rewrites = [
    smtstringTheory.smtstr_len_concat,
    smtstringTheory.smtstr_len_substr,
    smtstringTheory.smtstr_len_at,
    smtstringTheory.smtstr_len_nonnegative,
    smtstringTheory.smtstr_len_char,
    smtstringz3Theory.seq_unit_length,
    smtstringz3Theory.seq_tail_length,
    smtstringz3Theory.seq_eq_def,
    integerTheory.int_ge,
    integerTheory.INT_LE_ADDR
  ]

  val length_nonnegative = Drule.GEN_ALL smtstringTheory.smtstr_len_nonnegative

  (* Arithmetic reads a string length as an arbitrary integer, so it is
     given that each one in [t] is not negative. *)
  fun with_lengths_nonnegative arith_prove t =
    let
      fun is_length u =
        Term.is_comb u andalso
        Term.is_const (Term.rator u) andalso
        (case Term.dest_thy_const (Term.rator u) of
           {Thy = "smtstring", Name = "smtstr_len", ...} => true
         | _ => false)
      val lengths = ref Term.empty_tmset
      val () =
        SmtResource.app_dag (fn u =>
          if is_length u then lengths := HOLset.add (!lengths, u) else ()) t
      val facts =
        List.map (fn length =>
            Thm.SPEC (Term.rand length) length_nonnegative)
          (HOLset.listItems (!lengths))
      val implication =
        arith_prove
          (boolSyntax.list_mk_imp (List.map Thm.concl facts, t))
    in
      List.foldl (fn (fact, theorem) => Thm.MP theorem fact)
        implication facts
    end

  fun length_arith_prove arith_prove t =
    let
      val normalized =
        Conv.THENC
          (simpLib.SIMP_CONV
             (simpLib.++ (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
             length_arith_rewrites,
           evaluate_closed_conv ground_eval_conv) t
      val t' = boolSyntax.rhs (Thm.concl normalized)
      val _ = if Term.aconv t t' then
          raise ERR "length_arith_prove"
            "length normalization did not change the conclusion"
        else ()
      (* Without a number there is nothing for arithmetic to decide. *)
      val _ =
        if Term.aconv t' boolSyntax.T orelse
           SmtResource.exists_dag (Library.is_number_type o Term.type_of) t'
        then ()
        else raise ERR "length_arith_prove" "no number in the conclusion"
    in
      Thm.EQ_MP (Thm.SYM normalized)
        ((if Term.aconv t' boolSyntax.T then boolTheory.TRUTH
          else with_lengths_nonnegative arith_prove t')
         handle Feedback.HOL_ERR holerr =>
           raise ERR "length_arith_prove"
             ("arithmetic prover rejected normalized conclusion " ^
              Library.term_to_string t' ^ ": " ^
              Feedback.message_of holerr))
    end
    handle Conv.UNCHANGED =>
      raise ERR "length_arith_prove"
        "length normalization did not change the conclusion"
         | Fail message =>
      raise ERR "length_arith_prove"
        ("length/arithmetic replay failed: " ^ message)

  val seq_shape_rules = [
    smtstringz3Theory.smtstr_at_index,
    smtstringz3Theory.smtstr_at_length,
    smtstringz3Theory.seq_nth_i_to_code_char_z3_index,
    smtstringz3Theory.seq_nth_i_to_code_char_z3,
    smtstringz3Theory.seq_nth_i_to_code_char,
    smtstringz3Theory.seq_nth_i_to_code,
    smtstringz3Theory.seq_nth_i_at,
    smtstringz3Theory.seq_nth_i_unit,
    smtstringz3Theory.seq_nth_i_bound,
    smtstringz3Theory.seq_nth_i_mod_2exp18,
    smtstringz3Theory.unicode_mod_2exp18_eq,
    smtstringz3Theory.seq_head_tail_int,
    smtstringz3Theory.seq_head_tail_int_zero_left,
    smtstringz3Theory.seq_prefixof_singleton,
    smtstringz3Theory.seq_prefixof_head
  ]

  val symbolic_normalizations = [
    smtstringTheory.smtstr_lt_irrefl,
    smtstringTheory.smtstr_le_refl,
    smtstringTheory.smtstr_concat_assoc,
    smtstringTheory.smtstr_concat_nil_left,
    smtstringTheory.smtstr_concat_nil_right,
    smtstringTheory.smtstr_concat_middle_singleton,
    smtstringTheory.smtstr_singleton_concat_middle,
    smtstringTheory.smtstr_prefixof_refl,
    smtstringTheory.smtstr_suffixof_refl,
    smtstringTheory.smtstr_contains_refl,
    (* Normalize with the complete iff; the directional rule below lets the
       bounded prover consume a known straddling witness directly. *)
    smtstringTheory.smtstr_contains_concat,
    (* A singleton occurrence cannot split into two nonempty strings.  These
       representation laws reduce that general boundary fact to the complete
       list split in APPEND_EQ_SING; concrete SMT characters discharge their
       code-point side condition during simplification. *)
    smtstringTheory.smtstr_concat_def,
    smtstringTheory.smtstr_eq_singleton,
    smtstringTheory.smtstr_rep_eq_nil,
    listTheory.APPEND_EQ_SING,
    smtstringTheory.smtstr_prefixof_singleton
  ] @ seq_shape_rules @ [
    smtstringz3Theory.char_word18_w2n_n2w,
    smtstringz3Theory.char_num_of_int,
    smtstringz3Theory.char_seq_unit_at,
    smtstringz3Theory.char_seq_unit_inv,
    smtstringz3Theory.seq_unit_def,
    smtstringz3Theory.seq_eq_def,
    smtstringTheory.smtstr_update_def,
    smtstringTheory.smtstr_len_def
  ]

  val symbolic_lemmas = [
    smtstringTheory.smtstr_len_eq_zero,
    smtstringTheory.smtstr_prefixof_decompose,
    smtstringTheory.smtstr_suffixof_decompose,
    smtstringTheory.smtstr_contains_decompose,
    smtstringTheory.smtstr_prefixof_refl,
    smtstringTheory.smtstr_suffixof_refl,
    smtstringTheory.smtstr_contains_refl,
    smtstringTheory.smtstr_prefixof_singleton,
    smtstringTheory.smtstr_prefixof_imp_contains,
    smtstringTheory.smtstr_suffixof_imp_contains,
    smtstringTheory.smtstr_contains_concat_straddling,
    smtstringTheory.smtstr_prefixof_trans,
    smtstringTheory.smtstr_suffixof_trans,
    smtstringTheory.smtstr_contains_trans
  ] @ seq_shape_rules @ [
    smtstringz3Theory.char_word18_w2n_n2w,
    smtstringz3Theory.char_num_of_int,
    smtstringz3Theory.char_seq_unit_at,
    smtstringz3Theory.char_seq_unit_inv,
    smtstringz3Theory.seq_unit_def,
    smtstringz3Theory.seq_eq_def
  ]

  val symbolic_concat_names =
    const_name_set (smtstring_consts "smtstring" ["smtstr_concat"])

  val string_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "smtstr", Args = []}

  val symbolic_string_names =
    const_name_set
      (smtstring_consts "smtstring"
        ["smtstr_at", "smtstr_concat", "smtstr_len", "smtstr_update",
         "smtstr_lt", "smtstr_le", "smtstr_prefixof", "smtstr_suffixof",
         "smtstr_contains", "smtstr_replace_all"] @
       smtstring_consts "smtstringz3" ["seq_nth_i", "seq_unit"])

  fun is_symbolic_string_goal t = mentions_any symbolic_string_names t

  (* Certificate numerals select one length schema and four position schemas.
     Code-point literals are deliberately ignored: expanding
     GENLIST at (say) Unicode 196607 would be both irrelevant and unbounded.
     SPECL fixes only the leading schema index; EVAL expands a concrete
     GENLIST and REDUCE_CONV normalizes SUC/numeral side conditions. *)
  val seq_position_names =
    const_name_set
      (smtstring_consts "smtstring" ["smtstr_at"] @
       smtstring_consts "smtstringz3" ["seq_nth_i", "seq_tail"])

  val seq_length_names =
    const_name_set (smtstring_consts "smtstring" ["smtstr_len"])

  fun dest_seq_position_numeral tm =
    let
      val (head, args) = boolSyntax.strip_comb tm
      val _ = is_named_const seq_position_names head orelse
        raise ERR "dest_seq_position_numeral" "not a seq position"
      val raw_index = List.last args
      val index =
        if numSyntax.is_numeral raw_index then raw_index
        else if Type.compare (Term.type_of raw_index, intSyntax.int_ty) =
                EQUAL then
          numSyntax.mk_numeral
            (Arbint.toNat (intSyntax.int_of_term raw_index))
        else boolSyntax.rhs (Thm.concl
          (simpLib.SIMP_CONV
            (simpLib.++ (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
            [smtstringz3Theory.char_num_of_int,
             smtstringz3Theory.char_num_zero] raw_index))
      val _ = numSyntax.is_numeral index orelse
        raise ERR "dest_seq_position_numeral" "position is symbolic"
    in
      index
    end

  fun dest_seq_length_numeral tm =
    let
      val (left, right) = boolSyntax.dest_eq tm
      fun dest (length, integer) =
        let
          val (head, args) = boolSyntax.strip_comb length
          val _ = is_named_const seq_length_names head andalso
            List.length args = 1 orelse
            raise ERR "dest_seq_length_numeral" "not a length equality"
          val numeral = intSyntax.dest_injected integer
          val _ = numSyntax.is_numeral numeral orelse
            raise ERR "dest_seq_length_numeral" "length is symbolic"
        in
          numeral
        end
    in
      dest (left, right)
      handle Feedback.HOL_ERR _ => dest (right, left)
    end

  (* Solver proofs share large Boolean and bit-vector subterms heavily.
     [HolKernel.find_terms] follows the displayed term tree and therefore
     revisits those shared nodes exponentially.  Traverse the HOL term DAG
     once when collecting replay parameters. *)
  fun dag_matching_terms predicate target =
    let
      fun children term pending =
        if Term.is_comb term then
          let val (operator, operand) = Term.dest_comb term
          in operator :: operand :: pending end
        else if Term.is_abs term then
          let val (_, body) = Term.dest_abs term in body :: pending end
        else
          pending
      fun collect _ found [] = found
        | collect seen found (term :: pending) =
            if HOLset.member (seen, term) then
              collect seen found pending
            else
              let
                val seen = HOLset.add (seen, term)
                val found = if predicate term then term :: found else found
              in
                collect seen found (children term pending)
              end
    in
      collect (HOLset.empty Term.compare) [] [target]
    end

  fun distinct_numerals dest target =
    HOLset.listItems
      (HOLset.addList (Term.empty_tmset,
        List.map dest (dag_matching_terms (Lib.can dest) target)))

  fun has_contextual_index_target target =
    not (List.null
      (distinct_numerals dest_seq_position_numeral target))

  val seq_instance_normalizations = [
    smtstringz3Theory.char_word18_w2n_n2w,
    integerTheory.int_ge,
    smtstringz3Theory.smtstr_from_code_length_valid,
    smtstringz3Theory.smtstr_from_to_code_length_one,
    smtstringz3Theory.seq_head_tail_word18,
    smtstringz3Theory.seq_head_tail_word18_eq,
    smtstringz3Theory.char_num_of_int,
    smtstringz3Theory.char_num_zero,
    smtstringz3Theory.seq_nth_i_mod_2exp18,
    smtstringz3Theory.seq_unit_def,
    smtstringz3Theory.seq_eq_def,
    smtstringTheory.smtstr_concat_def,
    smtstringTheory.smtstr_rep_def
  ]

  val seq_alias_normalizations = [
    smtstringz3Theory.smtstr_from_to_code_length_one,
    smtstringz3Theory.seq_unit_def,
    smtstringz3Theory.seq_eq_def,
    smtstringTheory.smtstr_concat_nil_left
  ]

  fun seq_normalization rewrites target =
    let
      val numeric =
        (simpLib.SIMP_CONV (bossLib.srw_ss())
           [smtstringz3Theory.char_num_of_int,
            smtstringz3Theory.char_num_zero,
            smtstringz3Theory.char_word18_w2n_n2w] target
         handle Conv.UNCHANGED => Thm.REFL target)
      val numeric_target = boolSyntax.rhs (Thm.concl numeric)
      val head_tail =
        (simpLib.SIMP_CONV (bossLib.srw_ss())
           [smtstringz3Theory.seq_head_tail_word18,
            smtstringz3Theory.seq_head_tail_word18_eq] numeric_target
         handle Conv.UNCHANGED => Thm.REFL numeric_target)
      val priority = Thm.TRANS numeric head_tail
      val priority_target = boolSyntax.rhs (Thm.concl priority)
      val normalized =
        (simpLib.SIMP_CONV (bossLib.srw_ss()) rewrites priority_target
         handle Conv.UNCHANGED => Thm.REFL priority_target)
    in
      Thm.TRANS priority normalized
    end

  fun seq_alias_normalization target =
    (simpLib.SIMP_CONV boolSimps.bool_ss
       seq_alias_normalizations target
     handle Conv.UNCHANGED => Thm.REFL target)

  fun alias_metis_target target =
    let val normalization = seq_alias_normalization target in
      (boolSyntax.rhs (Thm.concl normalization),
       fn proof => Thm.EQ_MP (Thm.SYM normalization) proof)
    end

  fun prove_alias_metis lemmas target =
    let val (query, back) = alias_metis_target target in
      back (with_metis_limit (metisLib.METIS_PROVE lemmas) query)
    end

  fun replay_parametric_seq_prove target =
    let
      (* Length schemas carry their controlling numeral in a premise, so
         inspect the whole target for lengths.  Position schemas are selected
         from the certificate conclusion; this avoids specializing unrelated
         indices from a large shared assertion context. *)
      val (_, conclusion) = boolSyntax.strip_imp target
      val lengths = distinct_numerals dest_seq_length_numeral target
      val positions =
        distinct_numerals dest_seq_position_numeral conclusion
      val _ = null lengths andalso null positions andalso
        raise ERR "replay_parametric_seq_prove"
          "no concrete length or sequence-position numeral"
      fun eval_genlist tm =
        let
          val (_, length) = listSyntax.dest_genlist tm
          val _ = numSyntax.is_numeral length orelse
            raise ERR "replay_parametric_seq_prove"
              "GENLIST length is symbolic"
        in
          computeLib.EVAL_CONV tm
        end
      fun eval_rule theorem =
        Conv.CONV_RULE (Conv.TOP_DEPTH_CONV eval_genlist) theorem
        handle Conv.UNCHANGED => theorem
      fun reduce_rule theorem =
        reduceLib.REDUCE_RULE theorem
        handle Conv.UNCHANGED => theorem
      fun specialize theorem numeral =
        reduce_rule (eval_rule (Drule.SPECL [numeral] theorem))
      val length_instances =
        List.map (specialize smtstringz3Theory.seq_length_decompose) lengths
      val position_instances =
        List.concat (List.map (fn numeral =>
          List.map (fn theorem => specialize theorem numeral)
            [smtstringz3Theory.smtstr_at_length_num,
             smtstringz3Theory.smtstr_at_index_num,
             smtstringz3Theory.smtstr_at_unit,
             smtstringz3Theory.seq_split_at,
             smtstringz3Theory.seq_concat_position,
             smtstringz3Theory.seq_tail_step_guard,
             smtstringz3Theory.seq_tail_step]) positions)
      fun orient theorem =
        let
          val equality = simpLib.SIMP_RULE boolSimps.bool_ss
            [smtstringz3Theory.seq_eq_def] theorem
        in
          Conv.CONV_RULE
            (Conv.QCONV (Conv.TOP_DEPTH_CONV
              SmtReplayCanon.reorient_equality_conv)) equality
        end
      fun canonicalize rewrites oriented =
        Drule.SPEC_ALL (simpLib.SIMP_RULE (bossLib.srw_ss()) rewrites oriented)
      val oriented = List.map orient
        (length_instances @ position_instances)
      val instances = List.map
        (canonicalize seq_instance_normalizations) oriented
      val alias = canonicalize seq_alias_normalizations
      val support = List.map (alias o orient) [
        smtstringTheory.smtstr_len_nonnegative,
        integerTheory.INT_LE_ANTISYM,
        smtstringz3Theory.seq_head_tail_int_zero_left,
        smtstringz3Theory.seq_head_tail_word18,
        smtstringz3Theory.concat_singleton_prefix_length,
        smtstringTheory.smtstr_concat_middle_singleton,
        smtstringTheory.smtstr_singleton_concat_middle
      ]
      val normalization =
        seq_normalization seq_instance_normalizations target
      val normalized_target = boolSyntax.rhs (Thm.concl normalization)
      val exact = Lib.total (Lib.tryfind (fn theorem =>
        let
          val substitution =
            Term.match_term (Thm.concl theorem) normalized_target
          val instance = Drule.INST_TY_TERM substitution theorem
        in
          if Term.aconv (Thm.concl instance) normalized_target then instance
          else raise ERR "replay_parametric_seq_prove"
            "specialized schema has a different conclusion"
        end)) (instances @ support)
    in
      if Term.aconv normalized_target boolSyntax.T then
        Thm.EQ_MP (Thm.SYM normalization) boolTheory.TRUTH
      else case exact of
        SOME proof => Thm.EQ_MP (Thm.SYM normalization) proof
      | NONE =>
          let
            val fallback_instances = List.map alias oriented
            val fallback_normalization =
              seq_alias_normalization target
            val fallback_target =
              boolSyntax.rhs (Thm.concl fallback_normalization)
            val proof = with_metis_limit (fn () =>
              metisLib.METIS_PROVE
                (fallback_instances @ support) fallback_target) ()
          in
            Thm.EQ_MP (Thm.SYM fallback_normalization) proof
          end
    end

  (* One budgeted symbolic implementation serves both the String th-lemma
     ladder and Z3's rewrite ladder.  Keep the resource classification at
     this shared boundary so neither consumer can relabel a refusal as an
     ordinary unsupported shape. *)
  val prove_symbolic_lemmas = prove_alias_metis symbolic_lemmas

  fun symbolic_string_prove_with guard lemmas t =
    guard (fn t =>
      if not (is_symbolic_string_goal t) orelse
         mentions_any
           (const_name_set
             (smtstring_consts "smtstringz3" ["aut_accept"])) t then
        raise ERR "symbolic_string_prove"
          "no supported symbolic string term"
      else
        (* Equations between concatenations, by cancellation and
           lengths. *)
        SmtResource.or_else (fn () =>
        SmtResource.or_else (fn () =>
        profile "string-symbolic(1)(word-equations)"
          SmtSeqEquations.cancel_prove t)
          (fn () =>
         profile "string-symbolic(2)(parametric-seq)"
           replay_parametric_seq_prove t))
          (fn () =>
         (* E1(b): normalization plus bounded first-order search is the
            general symbolic String-family procedure and has a loud failure
            boundary. *)
         profile "string-symbolic(3)(general)"
           (fn target =>
             SmtResource.or_else (fn () =>
             profile "string-symbolic(general:lemma-set)" lemmas target)
               (fn () =>
              with_metis_limit (fn () =>
                Tactical.default_prover (target,
                  Tactical.THEN
                    (bossLib.RW_TAC
                       (simpLib.++
                         (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
                       symbolic_normalizations,
                     Tactical.THEN
                       (Tactic.CONV_TAC
                          (Conv.TRY_CONV
                             (evaluate_closed_conv ground_eval_conv)),
                        bossLib.METIS_TAC symbolic_lemmas)))) ())) t)) t

  val symbolic_string_core =
    symbolic_string_prove_with (with_string_budget "symbolic")
      prove_symbolic_lemmas

  val symbolic_string_prove =
    SmtSeqEquations.with_split symbolic_string_core

  val regex_normalizations = [
    smtstringz3Theory.seq_unit_def,
    smtstringTheory.re_nullable_def,
    smtstringTheory.re_deriv_def,
    smtstringTheory.reglan_power_deriv_def,
    smtstringTheory.reglan_loop_deriv_def,
    smtstringTheory.smt_in_re_loop_singleton,
    smtstringTheory.smt_in_re_loop_nullable_singleton,
    smtstringTheory.smt_in_re_loop_empty,
    smtstringTheory.re_deriv_loop_singleton,
    smtstringTheory.re_deriv_loop_nullable_singleton,
    smtstringTheory.smt_in_re_star_allchar,
    smtstringTheory.smt_in_re_plus_allchar,
    smtstringTheory.smt_in_re_def,
    smtstringTheory.smtstr_len_def,
    smtstringz3Theory.aut_accept_zero,
    smtstringz3Theory.aut_accept_none,
    smtstringz3Theory.aut_accept_transition_int,
    smtstringz3Theory.aut_accept_empty,
    smtstringz3Theory.aut_accept_loop_range_length_int,
    smtstringz3Theory.smt_in_loop_range_nth_at,
    smtstringz3Theory.smt_in_power_range_nth_at,
    smtstringz3Theory.aut_accept_empty_terminal_int
  ]

  val regex_lemmas = [
    smtstringTheory.re_nullable_def,
    smtstringTheory.smt_in_re_loop_singleton,
    smtstringTheory.smt_in_re_loop_nullable_singleton,
    smtstringTheory.smt_in_re_loop_empty,
    smtstringTheory.re_deriv_loop_singleton,
    smtstringTheory.re_deriv_loop_nullable_singleton,
    smtstringTheory.smt_in_re_star_allchar,
    smtstringTheory.smt_in_re_plus_allchar,
    smtstringTheory.re_deriv_correct,
    smtstringTheory.re_nullable_correct,
    smtstringz3Theory.aut_accept_nonnullable_length,
    smtstringz3Theory.aut_accept_nonnullable_length_int,
    smtstringz3Theory.aut_accept_range_length_int,
    smtstringz3Theory.aut_accept_range_length_zero,
    smtstringz3Theory.aut_accept_loop_positive_length_zero,
    smtstringz3Theory.aut_accept_loop_positive_length_seq_unit,
    smtstringz3Theory.aut_accept_plus_allchar_length_one,
    smtstringz3Theory.aut_accept_step,
    smtstringz3Theory.aut_accept_transition,
    smtstringz3Theory.aut_accept_transition_int,
    smtstringz3Theory.aut_accept_empty,
    smtstringz3Theory.aut_accept_none,
    smtstringz3Theory.aut_accept_loop_range_length_int,
    smtstringz3Theory.smt_in_loop_range_nth_at,
    smtstringz3Theory.smt_in_power_range_nth_at,
    smtstringz3Theory.aut_accept_empty_terminal_int
  ]

  val regex_names =
    const_name_set
      (smtstring_consts "smtstring" ["smt_in_re"] @
       smtstring_consts "smtstringz3" ["aut_accept"])

  (* Length facts are implications whose automaton premise already occurs in
     the goal.  Match the parametric theorem after introducing that premise,
     then reduce only its concrete numeral/code-point side conditions. *)
  val parametric_regex_length_rules = [
    smtstringz3Theory.aut_accept_range_length_int,
    smtstringz3Theory.aut_accept_loop_range_length_int,
    smtstringz3Theory.aut_accept_loop_positive_length_zero,
    smtstringz3Theory.aut_accept_loop_positive_length_seq_unit,
    smtstringz3Theory.aut_accept_plus_allchar_length_one
  ]

  (* Numeral reduction shared by the regex-length and automaton rungs; the
     simpset is built once rather than per replay step. *)
  val char_representation_bridge_theorems =
    [smtstringz3Theory.seq_unit_inv_def,
     smtstringz3Theory.seq_unit_inv_unit,
     smtstringz3Theory.char_word18_w2n_n2w,
     smtstringz3Theory.char_word18_n2w_w2n,
     smtstringz3Theory.unicode_mod_2exp18_eq,
     smtstringz3Theory.char_num_of_int]

  val regex_normalization_theorems =
    [smtstringTheory.smtstr_len_nonnegative,
     integerTheory.int_ge,
     smtstringz3Theory.aut_accept_none,
     smtstringz3Theory.num_not_leq_prev,
     smtstringz3Theory.char_num_zero,
     smtstringz3Theory.seq_unit_def,
     smtstringz3Theory.seq_nth_i_unit,
     smtstringz3Theory.seq_nth_i_bound,
     smtstringz3Theory.seq_nth_i_mod_2exp18] @
    char_representation_bridge_theorems

  val regex_reduce_ss = simpLib.++
    (simpLib.++
      (simpLib.++ (boolSimps.bool_ss, numSimps.REDUCE_ss),
       intSimps.INT_REDUCE_ss),
     simpLib.rewrites regex_normalization_theorems)

  fun regex_normalize term = Conv.QCONV
    (simpLib.SIMP_CONV regex_reduce_ss [])
    term

  fun replay_parametric_regex_length_prove target =
    let
      val normalized_target = target
      val target_premise =
        Lib.fst (boolSyntax.dest_imp normalized_target)
      fun instantiate rule =
        let
          val rule_premise =
            Lib.fst (boolSyntax.dest_imp (Thm.concl rule))
          fun match_premise premise =
            let
              val normalized_premise =
                boolSyntax.rhs (Thm.concl (regex_normalize premise))
            in
              Term.match_term normalized_premise target_premise
            end
          val substitution =
            Lib.tryfind match_premise (boolSyntax.strip_conj rule_premise)
          val instance = Drule.INST_TY_TERM substitution rule
          val instance = simpLib.SIMP_RULE regex_reduce_ss [] instance
          val _ = Term.aconv (Thm.concl instance) normalized_target orelse
            raise ERR "replay_parametric_regex_length_prove"
              "specialized length rule has the wrong conclusion"
        in
          instance
        end
    in
      Lib.tryfind instantiate parametric_regex_length_rules
    end

  fun is_regex_goal t = mentions_any regex_names t

  val regex_smt_in_re = Term.prim_mk_const
    {Thy = "smtstring", Name = "smt_in_re"}
  val regex_none = Term.prim_mk_const {Thy = "smtstring", Name = "reglan_none"}
  val regex_inter =
    Term.prim_mk_const {Thy = "smtstring", Name = "reglan_inter"}
  val regex_comp = Term.prim_mk_const {Thy = "smtstring", Name = "reglan_comp"}

  fun membership string regex = Term.list_mk_comb
    (regex_smt_in_re, [string, regex])

  fun dest_membership t = case boolSyntax.strip_comb t of
      (head, [word, regex]) =>
        if Term.same_const head regex_smt_in_re then (word, regex)
        else raise ERR "dest_membership" "not regular-language membership"
    | _ => raise ERR "dest_membership" "not regular-language membership"

  fun specialize_result law =
    let
      val generic = Drule.SPEC_ALL law
      val (_, result) = boolSyntax.dest_imp (Thm.concl generic)
    in fn goal =>
      Drule.INST_TY_TERM (Term.match_term result goal) generic
    end

  val membership_equiv = specialize_result smtstringTheory.smt_in_re_equiv
  val membership_subset = specialize_result smtstringTheory.smt_in_re_subset
  val membership_inter = Conv.REWR_CONV smtstringTheory.smt_in_re_inter
  val membership_complement = Conv.REWR_CONV smtstringTheory.smt_in_re_comp

  fun member_equivalence left right =
    let
      val (word, r) = dest_membership left
      val (other, s) = dest_membership right
      val same_word = SmtRegLanProve.new_operand_equality ()
      fun whole_languages () =
        let
          val equiv = SmtRegLanDecide.equiv_prove (r, s)
          val rule = membership_equiv
            (boolSyntax.mk_eq (left, membership word s))
          val theorem = SmtReplayTermBridge.match_mp rule equiv
        in
          SmtReplayTermBridge.align_conclusion (boolSyntax.mk_eq (left, right))
            theorem
        end
      fun shifted () = SmtRegLanDecide.shifted_equiv (left, right)
    in
      if same_word (word, other)
      then SmtResource.or_else whole_languages shifted
      else shifted ()
    end

  (* Sign the memberships of one word, then combine them into one language.
     The inclusion search sees the intersection only once. *)
  fun signed_membership fact =
    let val t = Thm.concl fact in
      case Lib.total boolSyntax.dest_neg t of
        NONE => (dest_membership t, fact)
      | SOME atom =>
          let
            val (word, r) = dest_membership atom
            val comp = Term.mk_comb (regex_comp, r)
            val proof = Thm.EQ_MP
              (Thm.SYM (membership_complement (membership word comp))) fact
          in ((word, comp), proof) end
    end

  fun member_implication facts (word, rhs) =
    let
      val signed = List.mapPartial (Lib.total signed_membership) facts
      val same_word = SmtRegLanProve.new_operand_equality ()
      fun matching ((other, r), th) =
        if same_word (word, other) then
          SOME (r, SmtReplayTermBridge.align_conclusion
            (membership word r) th)
        else NONE
      fun intersect ((a, left), (b, right)) =
        let val r = Term.list_mk_comb (regex_inter, [a, b])
        in (r, Thm.EQ_MP (Thm.SYM (membership_inter (membership word r)))
                   (Thm.CONJ left right)) end
      val right = membership word rhs
      fun whole_languages () =
        let
          val (lhs, premise) =
            case List.mapPartial matching signed of
              first :: rest => List.foldl intersect first rest
            | [] => raise ERR "member_implication"
                "no memberships of this word"
          val left = membership word lhs
          val rule = membership_subset (boolSyntax.mk_imp (left, right))
        in
          Thm.MP (Thm.MP rule (SmtRegLanDecide.subset_prove (lhs, rhs)))
            premise
        end
    in
      SmtResource.or_else whole_languages (fn () =>
        SmtRegLanDecide.shifted_implication (List.map #2 signed) right)
    end

  fun member_target facts target =
    let
      val (negative, atom) =
        case Lib.total boolSyntax.dest_neg target of
          NONE => (false, target)
        | SOME atom => (true, atom)
      val (word, r) = dest_membership atom
      fun decide () =
        let val evaluated = SmtRegLanDecide.member_conv atom in
          if negative then Drule.EQF_ELIM evaluated
          else Drule.EQT_ELIM evaluated
        end
    in
      if null facts then decide ()
      else SmtResource.or_else (fn () =>
        if negative then
          let val r' = Term.mk_comb (regex_comp, r)
          in
            Thm.EQ_MP (membership_complement (membership word r'))
              (member_implication facts (word, r'))
          end
        else member_implication facts (word, r)) decide
    end

  fun member_rewrite target =
    let
      val (left, right) = boolSyntax.dest_eq target
      val left_member = Lib.can dest_membership left
      val right_member = Lib.can dest_membership right
      fun eliminate member destination =
        let
          val proof =
            if Term.aconv destination boolSyntax.T orelse
               Term.aconv destination boolSyntax.F then
              SmtRegLanDecide.member_conv member
            else Conv.REWR_CONV smtstringTheory.smt_in_re_to_re member
        in
          Thm.TRANS proof (SmtReplayTermBridge.nodewise_equality
            (boolSyntax.rhs (Thm.concl proof)) destination)
        end
    in
      if left_member andalso right_member then member_equivalence left right
      else if left_member then eliminate left right
      else if right_member then Thm.SYM (eliminate right left)
      else
        raise ERR "member_rewrite" "not a regular-language membership rewrite"
    end

  fun regex_member_prove target =
    let
      open boolSyntax
      val (assumptions, goal) = strip_imp_only target
      val combined =
        if null assumptions then NONE else SOME (list_mk_conj assumptions)
      val facts = Susp.delay (fn () =>
        case combined of
          NONE => []
        | SOME premise =>
            SmtSeqEquations.conjunctive_facts (Thm.ASSUME premise))
      fun deny conjunction =
        let
          val facts = SmtSeqEquations.conjunctive_facts
            (Thm.ASSUME conjunction) @ Susp.force facts
          val ((word, _), _) = Lib.tryfind signed_membership facts
          val impossible = member_implication facts (word, regex_none)
          val refuted = Drule.PART_MATCH dest_neg
            smtstringTheory.smt_in_re_none (Thm.concl impossible)
        in
          Thm.NOT_INTRO (Thm.DISCH conjunction
            (Thm.MP (Thm.NOT_ELIM refuted) impossible))
        end
      val proof =
        if is_eq goal then member_rewrite goal
        else if is_neg goal andalso is_conj (dest_neg goal) then
          deny (dest_neg goal)
        else
          let
            val atom = if is_neg goal then dest_neg goal else goal
            val _ = dest_membership atom
          in
            member_target (Susp.force facts) goal
          end
    in
      case (assumptions, combined) of
        ([_], SOME premise) => Thm.DISCH premise proof
      | (_, SOME premise) =>
          (* The working facts share one hypothesis. Build currying on
             names so the kernel does not compare the copied word terms
             while merging hypotheses. *)
          let
            val names = List.map (fn _ => Term.genvar Type.bool) assumptions
            val result = Term.genvar Type.bool
            val rule = mk_imp (list_mk_conj names, result)
            val facts = Drule.LIST_CONJ (List.map Thm.ASSUME names)
            val body = Thm.MP (Thm.ASSUME rule) facts
            val theorem = Thm.DISCH rule
              (List.foldr (fn (p, th) => Thm.DISCH p th) body names)
            val instance = Thm.INST
              ({redex = result, residue = goal} ::
               ListPair.map (fn (v, p) => {redex = v, residue = p})
                 (names, assumptions)) theorem
            val exact = SmtReplayTermBridge.align_conclusion goal proof
          in Thm.MP instance (Thm.DISCH premise exact) end
      | (_, NONE) => proof
    end

  val aut_accept_tm = Term.prim_mk_const
    {Thy = "smtstringz3", Name = "aut_accept"}
  val seq_nth_i_tm = Term.prim_mk_const
    {Thy = "smtstringz3", Name = "seq_nth_i"}
  val re_deriv_tm = Term.prim_mk_const
    {Thy = "smtstring", Name = "re_deriv"}
  val smt_len_tm = Term.prim_mk_const {Thy = "smtstring", Name = "smtstr_len"}

  fun aut_accept (s, k, r) = Term.list_mk_comb (aut_accept_tm, [s,k,r])

  fun dest_accept t =
    case boolSyntax.strip_comb t of
      (head, [s,k,r]) =>
        if Term.same_const head aut_accept_tm then (s,k,r)
        else raise ERR "dest_accept" "not an automaton state"
    | _ => raise ERR "dest_accept" "not an automaton state"

  fun transport_accept equivalence source destination =
    let
      val rule = Drule.PART_MATCH (#2 o boolSyntax.dest_imp)
        smtstringz3Theory.aut_accept_equiv
        (boolSyntax.mk_eq (Thm.concl source, destination))
    in
      Thm.EQ_MP (Thm.MP rule equivalence) source
    end

  val character_interval_simps =
    simpLib.++ (regex_reduce_ss, simpLib.rewrites
      [smtstringTheory.reglan_char_in_def, smtstringz3Theory.seq_nth_i_bound])

  fun numeric_guard t =
    let
      val atom = if boolSyntax.is_neg t then boolSyntax.dest_neg t else t
    in
      case boolSyntax.strip_comb atom of
        (_, a :: _) => Library.is_number_type (Term.type_of a)
        | _ => false
    end

  (* Convert an equality involving the actual bounded character, keeping
     any negation and the original proof's hypotheses. *)
  fun character_guard code bound theorem =
    let
      open boolSyntax
      val proposition = Thm.concl theorem
      val negative = is_neg proposition
      val atom = if negative then dest_neg proposition else proposition
      val (left, right) = dest_eq atom
      val width = fcpLib.index_type (Arbnum.fromInt 18)
      fun is_packed_code word =
        case Lib.total wordsSyntax.dest_n2w word of
          SOME (value, index) =>
            Type.compare (index, width) = EQUAL andalso
            Term.aconv (Susp.force code)
              (rhs (Thm.concl (regex_normalize value)))
        | NONE => false
      val _ = if is_packed_code left orelse is_packed_code right then ()
              else raise ERR "character_guard" "not a guard on this character"
      val numeric = mk_eq (wordsSyntax.mk_w2n left, wordsSyntax.mk_w2n right)
      val restore = Conv.REWR_CONV wordsTheory.w2n_11 numeric
      val restore = if negative then Thm.AP_TERM negation restore else restore
      val lifted = Thm.EQ_MP (Thm.SYM restore) theorem
      val unpack = Thm.MP (Drule.PART_MATCH (#1 o dest_imp)
        smtstringz3Theory.char_word18_w2n_n2w (Thm.concl bound)) bound
    in
      simpLib.SIMP_RULE character_interval_simps [unpack] lifted
    end

  fun arithmetic_from arith facts target =
    case List.find (Term.aconv target o Thm.concl) facts of
      SOME th => th
    | NONE =>
        let
          val normalize = Conv.QCONV
            (simpLib.SIMP_CONV character_interval_simps [])
          val premises = List.filter (numeric_guard o Thm.concl) facts
          val goal = boolSyntax.list_mk_imp (List.map Thm.concl premises,
                                            target)
          val normalized = normalize goal
          val residue = boolSyntax.rhs (Thm.concl normalized)
          val proof = if Term.aconv residue boolSyntax.T then boolTheory.TRUTH
            else arith residue
        in
          Drule.LIST_MP premises (Thm.EQ_MP (Thm.SYM normalized) proof)
        end

  (* A clause states an automaton successor, possibly paired with character
     bounds. Prove it from the negations of the other disjuncts. *)
  fun automaton_prove arith target =
    let
      open boolSyntax
      val (antecedents, body) = strip_imp_only target
      fun contains_accept term = List.exists (Lib.can dest_accept)
        (strip_conj term)
      val (destination, side) =
        if is_disj body then
          let val disjuncts = strip_disj body in
            case List.find contains_accept disjuncts of
              SOME goal =>
                (goal, List.filter (not o Term.aconv goal) disjuncts)
            | NONE => (F, disjuncts)
          end
        else if is_neg body then (F, [body])
        else (body, [])
      val _ =
        if Term.aconv destination F orelse contains_accept destination then ()
        else raise ERR "automaton_prove" "no successor or rejecting state"
      val guard = antecedents @ List.map mk_neg side
      val facts = List.concat (List.map
        (SmtSeqEquations.conjunctive_facts o Thm.ASSUME) guard)
      fun exact atom =
        case List.find (Term.aconv atom o Thm.concl) facts of
          SOME th => th
        | NONE => raise ERR "automaton_prove" "the state has no premise"
      fun initial () =
        let
          val opening = Conv.REWR_CONV smtstringz3Theory.aut_accept_zero
            destination
        in
          Thm.EQ_MP (Thm.SYM opening) (exact (rhs (Thm.concl opening)))
        end
      fun from_state source =
        let
          val (s,k,r) = dest_accept (Thm.concl source)
          val code = Term.list_mk_comb (seq_nth_i_tm, [s,k])
          val next_index = numSyntax.mk_suc k
          val after = aut_accept (s,next_index,
            Term.list_mk_comb (re_deriv_tm,[code,r]))
          fun advance () =
            let
              val transition = Drule.PART_MATCH (#2 o dest_imp)
                smtstringz3Theory.aut_accept_step_int
                (mk_eq (Thm.concl source, after))
              val in_bounds = arithmetic_from arith facts
                (#1 (dest_imp (Thm.concl transition)))
            in Thm.EQ_MP (Thm.MP transition in_bounds) source end
          val bound = Drule.PART_MATCH Lib.I smtstringz3Theory.seq_nth_i_bound
            (numSyntax.mk_leq (code,
              numSyntax.term_of_int SmtLib_String_Literal.max_code_point))
          val normalized_code = Susp.delay (fn () =>
            rhs (Thm.concl (regex_normalize code)))
          val guards = List.mapPartial
            (Lib.total (character_guard normalized_code bound)) facts
          fun finish stepped interval derivative =
            let
              val facts = interval :: bound :: guards @ facts
              val prove_numeric = arithmetic_from arith facts
              fun prove term =
                if is_conj term then
                  let val (a,b) = dest_conj term
                  in Thm.CONJ (prove a) (prove b) end
                else
                  case Lib.total dest_accept term of
                    SOME (t,j,out) =>
                      let
                        val _ = if Term.aconv s t then ()
                          else raise ERR "automaton_prove" "different strings"
                        val equality = prove_numeric (mk_eq (next_index, j))
                        val next = transport_accept (derivative out) stepped
                          (aut_accept (s,next_index,out))
                        val lift = Thm.AP_TERM
                          (Term.mk_comb (aut_accept_tm,s)) equality
                      in
                        Thm.EQ_MP (Thm.AP_THM lift out) next
                      end
                  | NONE => prove_numeric term
              fun impossible () =
                let
                  val empty = aut_accept (s,next_index,regex_none)
                  val next =
                    transport_accept (derivative regex_none) stepped empty
                  val law = Drule.PART_MATCH dest_neg
                    smtstringz3Theory.aut_accept_none empty
                in Drule.CONTR destination (Thm.MP (Thm.NOT_ELIM law) next) end
              fun reject () = SmtResource.or_else impossible
                (fn () => Drule.CONTR destination (prove_numeric F))
            in
              if Term.aconv destination F then reject ()
              else SmtResource.or_else (fn () => prove destination) reject
            end
          fun terminal () =
            let
              val law = Drule.PART_MATCH (lhs o #2 o dest_imp)
                smtstringz3Theory.aut_accept_end (Thm.concl source)
              val finished = arithmetic_from arith facts
                (#1 (dest_imp (Thm.concl law)))
              val nullable = Thm.EQ_MP (Thm.MP law finished) source
              val opening = Conv.REWR_CONV smtstringTheory.re_nullable_correct
                (Thm.concl nullable)
              val empty = Thm.EQ_MP opening nullable
              val denied = Drule.EQF_ELIM
                (SmtRegLanDecide.member_conv (Thm.concl empty))
            in Drule.CONTR destination (Thm.MP (Thm.NOT_ELIM denied) empty) end
        in
          SmtResource.or_else
            (fn () => SmtRegLanDecide.derivative_cases (code,r)
              (finish (advance ())))
            terminal
        end
      val result = SmtResource.or_else initial
        (fn () => Lib.tryfind from_state facts)
      val guarded = List.foldr (fn (p,th) => Thm.DISCH p th) result guard
    in
      if Term.aconv (Thm.concl guarded) target then guarded
      else
        Thm.MP (SmtSkeletonProve.propositional_prove
          (mk_imp (Thm.concl guarded,target))) guarded
    end

  fun regex_prove arith target =
    if is_regex_goal target then
      SmtResource.or_else (fn () => regex_member_prove target)
        (fn () => automaton_prove arith target)
    else raise ERR "regex_prove" "no regular-language observation"

  fun regex_side_conditions t =
    if not (is_regex_goal t) then
      raise ERR "regex_prove" "no regex membership or aut.accept term"
    else
      let
        (* Normalize once at the family boundary so every complete rung sees
           the identical checked Char/Int representation.  Schema matching
           remains on [regex_reduce_ss], so bridge knowledge still has one
           owner. *)
        val normalization = profile "regex(entry)(normalize-target)"
          regex_normalize t
        val normalized = boolSyntax.rhs (Thm.concl normalization)
        fun prove normalized =
          ((* E1(b): general instantiation for the named parametric
               regex-length schemas, with a loud shape boundary. *)
           profile "regex(1)(parametric-length)"
             replay_parametric_regex_length_prove normalized
           handle Feedback.HOL_ERR _ =>
           (* E1(b): bounded first-order search over the complete named regex
              lemma set used by this replay family. *)
           profile "regex(3)(bounded-metis)"
             (fn target => with_metis_limit
               (fn () => metisLib.METIS_PROVE regex_lemmas target) ())
             normalized
           handle Feedback.HOL_ERR _ =>
           (* E1(b): the general normalized regex/automaton procedure is
              terminal for the family and fails loudly when it cannot
              reconstruct a fact. *)
           profile "regex(4)(normalized-metis)"
             (fn target => with_metis_limit (fn () =>
               Tactical.default_prover (target,
                 Tactical.THEN
                   (bossLib.RW_TAC
                      (simpLib.++
                        (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
                      regex_normalizations,
                    bossLib.METIS_TAC regex_lemmas))) ()) normalized)
        val theorem = prove normalized
      in
        Thm.EQ_MP (Thm.SYM normalization) theorem
      end

  (* `rewrite` steps are a separate customer of the string theory.  Keep
     their entry point narrow: a failed string attempt must not turn an
     ordinary arithmetic rewrite into a string diagnostic. *)
  val string_theory_names =
    const_name_set
      (smtstring_consts "smtstring"
         ["smtstr_concat", "smtstr_len", "smtstr_substr", "smtstr_update",
          "smtstr_rev", "smtstr_at", "smtstr_prefixof", "smtstr_suffixof",
          "smtstr_contains",
          "smtstr_indexof", "smtstr_indexof_re", "smtstr_to_lower",
          "smtstr_to_upper", "smtstr_lt", "smtstr_le", "smtstr_replace",
          "smtstr_replace_all", "smtstr_replace_re",
          "smtstr_replace_re_all", "smtstr_is_digit", "smtstr_to_code",
          "smtstr_from_code", "smtstr_to_int", "smtstr_from_int",
          "smt_in_re", "reglan_to_re", "reglan_concat", "reglan_union",
          "reglan_inter", "reglan_diff", "reglan_comp", "reglan_star",
          "reglan_plus", "reglan_opt", "reglan_range", "reglan_power",
          "reglan_loop"] @
       smtstring_consts "smtstringz3"
         ["seq_unit", "seq_tail", "seq_eq", "seq_nth_i", "seq_stoi",
          "seq_digit", "char_is_digit", "char_bit", "aut_state",
          "aut_accept"] @
       smtstring_consts "string" ["string_lt", "string_le"])

  datatype family_scan_result =
      FamilyAbsent
    | FamilyFound of int
    | TraversalLimit of int

  (* The visited set starts at its 4093-bucket plateau. Physical identity
     decides whether a node has already been visited. *)
  fun new_pointer_seen () =
    let
      val table : unit SmtPointerTable.table = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 3, initial = 4093,
         plateau = 4093}
    in
      fn term => not (SmtPointerTable.mark table term)
    end

  fun is_string_theory_node term = is_named_const string_theory_names term

  fun scan_string_family maximum t =
    let
      fun scan target =
      let
          val seen = new_pointer_seen ()
          fun children term rest =
            if Term.is_comb term then
              let val (operator, operand) = Term.dest_comb term
              in operator :: operand :: rest end
            else if Term.is_abs term then
              let val (_, body) = Term.dest_abs term in body :: rest end
            else
              rest
          fun loop observed [] = FamilyAbsent
            | loop observed (term :: rest) =
                if seen term then
                  loop observed rest
                else
                  let
                    val observed = Int.min (maximum + 1, observed + 1)
                    val named_head =
                      let val (head, _) = boolSyntax.strip_comb term
                      in is_named_const string_theory_names head end
                      handle Feedback.HOL_ERR _ => false
                  in
                    if observed > maximum then
                      TraversalLimit observed
                    else if named_head orelse
                            is_named_const string_theory_names term then
                      FamilyFound observed
                    else
                      loop observed (children term rest)
                  end
        in
          loop 0 [target]
        end
    in
      case SmtResource.with_resource_step_time
          "String" "family-admission" scan t of
        FamilyAbsent => false
      | _ => true
    end

  (* Classification is deliberately non-declining: a traversal cap or a
     scan timeout means that the target is too large for this family, not
     that it ceased to be a String target.  The caller's named rung budget
     then declines it. *)
  fun has_string_theory_term t =
    scan_string_family maximum_nodes t
    handle Feedback.HOL_ERR error =>
      if SmtResource.is_limit error then true
      else raise Feedback.HOL_ERR error

  (* These are semantic rewrite facts, rather than a general-purpose simp
     set.  In particular, do not include METIS here: each rewrite rung must
     reconstruct the recorded equality by a targeted conversion. *)
  val rewrite_normalizations = [
    smtstringTheory.smtstr_len_rev,
    smtstringTheory.smtstr_rev_rev,
    smtstringTheory.smtstr_rev_concat,
    listTheory.REVERSE_APPEND,
    smtstringTheory.smtstr_concat_def,
    smtstringTheory.smtstr_substr_def,
    smtstringTheory.smtstr_concat_assoc,
    smtstringTheory.smtstr_concat_nil_left,
    smtstringTheory.smtstr_concat_nil_right,
    smtstringTheory.smtstr_update_def,
    smtstringTheory.smtstr_rev_def,
    smtstringTheory.smtstr_len_concat,
    smtstringTheory.smtstr_len_concat_rec,
    smtstringTheory.smtstr_len_eq_zero,
    smtstringTheory.smtstr_prefixof_refl,
    smtstringTheory.smtstr_suffixof_refl,
    smtstringTheory.smtstr_contains_refl,
    smtstringTheory.smtstr_lt_irrefl,
    smtstringTheory.smtstr_le_refl,
    smtstringTheory.smtstr_lt_imp_le,
    smtstringTheory.smt_in_re_deriv,
    smtstringTheory.smt_in_re_power_loop,
    smtstringz3Theory.seq_unit_def,
    smtstringz3Theory.seq_tail_def,
    smtstringz3Theory.seq_eq_def,
    smtstringz3Theory.seq_nth_i_compute,
    smtstringz3Theory.char_is_digit_def,
    smtstringz3Theory.seq_digit_def,
    smtstringz3Theory.seq_stoi_def,
    smtstringz3Theory.aut_state_def,
    smtstringz3Theory.aut_accept_compute
  ]

  val contextual_normalizations =
    ground_eval_thms @ rewrite_normalizations @ regex_normalizations @ [
      smtstringz3Theory.char_word18_w2n_n2w,
      smtstringz3Theory.char_num_of_int,
      smtstringz3Theory.char_seq_unit_at,
      smtstringz3Theory.char_seq_unit_inv
    ]

  (* Forward rules expose guarded consequences whose parameters occur in
     the String/regex context rather than in the replay target.  Such rules
     cannot be used reliably as ordinary simplifier rewrites because their
     range and loop parameters are not determined by the target subterm. *)
  val contextual_index_rules = [
    smtstringz3Theory.aut_accept_loop_range_nth_at,
    smtstringz3Theory.smt_in_loop_range_nth_at,
    smtstringz3Theory.smt_in_power_range_nth_at
  ]

  fun head term = #1 (boolSyntax.strip_comb term)

  val contextual_forward_heads =
    List.map
      (head o #1 o boolSyntax.dest_imp o Thm.concl o Drule.SPEC_ALL)
      (List.concat (List.map Drule.RES_CANON contextual_index_rules))

  fun contextual_forward context =
    let
      fun candidate premise =
        let val operator = head premise in
          List.exists (fn schema =>
            not (Term.is_const schema) orelse
            Term.is_const operator andalso Term.same_const operator schema)
            contextual_forward_heads
        end
    in
      if List.exists candidate context then
        Tactical.map_every Tactic.IMP_RES_TAC contextual_index_rules
      else Tactical.ALL_TAC
    end

  type contextual_index_cache = {
    entries : (Term.term * Thm.thm) list ref,
    hits : int ref,
    misses : int ref
  }

  fun new_contextual_index_cache () : contextual_index_cache = {
    entries = ref [], hits = ref 0, misses = ref 0
  }

  (* Build every exact specialization selected by the asserted context.  The
     indexed schema alone is not a cache key: two assertions can use the
     same rule and index while differing in their string, range, power or
     automaton state.  Retain the normalized implication as the key so the
     cached theorem is tied to the assertion instance that justified it. *)
  fun contextual_index_candidates index_metis context numeral rule =
    let
      val indexed = Thm.INST
        [{redex = Term.mk_var ("j", numSyntax.num), residue = numeral}] rule
      val schema_premise = Lib.fst (boolSyntax.dest_imp (Thm.concl indexed))
      val schema_anchor = List.last (boolSyntax.strip_conj schema_premise)
      val anchors = List.concat (List.map
        (dag_matching_terms (Lib.can (Term.match_term schema_anchor))) context)
      fun candidate anchor =
        let
          val substitution = Term.match_term schema_anchor anchor
          val instance = Drule.INST_TY_TERM substitution indexed
          val aliases = simpLib.SIMP_RULE boolSimps.bool_ss
            [integerTheory.int_ge,
             smtstringTheory.smtstr_len_nonnegative] instance
          val reduced = reduceLib.REDUCE_RULE aliases
            handle Conv.UNCHANGED => aliases
          val key = Thm.concl reduced
          fun prove () =
            let
              val premise = Lib.fst (boolSyntax.dest_imp key)
              val premise_theorem = Tactical.TAC_PROOF ((context, premise),
                Tactical.THEN
                  (bossLib.ASM_SIMP_TAC
                     (simpLib.++ (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
                     [integerTheory.int_ge,
                      smtstringTheory.smtstr_len_nonnegative],
                   index_metis))
            in
              Drule.MATCH_MP reduced premise_theorem
            end
        in
          (key, prove)
        end
      fun unique _ [] = []
        | unique seen ((entry as (key, _)) :: rest) =
            if HOLset.member (seen, key) then unique seen rest
            else entry :: unique (HOLset.add (seen, key)) rest
    in
      unique Term.empty_tmset (List.map candidate anchors)
    end

  fun cached_contextual_index_facts
      (cache : contextual_index_cache) index_metis context numeral rule =
    let
      fun lookup key [] = NONE
        | lookup key ((cached_key, theorem) :: rest) =
            if Term.aconv cached_key key then SOME theorem
            else lookup key rest
      fun fetch (key, prove) =
        case lookup key (!(#entries cache)) of
          SOME theorem =>
            (#hits cache := !(#hits cache) + 1; SOME theorem)
        | NONE =>
            let
              val _ = #misses cache := !(#misses cache) + 1
            in
              case Lib.total prove () of
                SOME theorem =>
                  (#entries cache := (key, theorem) :: !(#entries cache);
                   SOME theorem)
              | NONE => NONE
            end
    in
      List.mapPartial fetch
        (contextual_index_candidates index_metis context numeral rule)
    end

  fun indexed_char_clause fact target =
    let
      val clause = Drule.MATCH_MP
        smtstringz3Theory.char_bit_eq_clause fact
      val substitution = Term.match_term (Thm.concl clause) target
      val exact = Drule.INST_TY_TERM substitution clause
      val _ = Term.aconv (Thm.concl exact) target orelse
        raise ERR "indexed_char_clause" "target mismatch"
    in
      exact
    end

  fun indexed_unit_inv_at fact target =
    let
      val target_left = boolSyntax.lhs target
      val target_right = boolSyntax.rhs target
      val n2w = Term.rator target_right
      val unit_inv = smtstringz3Theory.char_seq_unit_inv
      val substitution = profile "string-contextual(unit-inv-match)"
        (fn () => Term.match_term
          (boolSyntax.lhs (Thm.concl unit_inv)) target_left) ()
      val unit_inv = Drule.INST_TY_TERM substitution unit_inv
      val original_word = boolSyntax.rhs (Thm.concl unit_inv)
      val indexed_words = profile "string-contextual(unit-inv-ap-term)"
        (fn () => Thm.AP_TERM n2w fact) ()
      fun reduce term =
        Conv.RAND_CONV
          (Conv.RAND_CONV
            (simpLib.SIMP_CONV boolSimps.bool_ss
              [smtstringz3Theory.char_num_of_int,
               smtstringz3Theory.char_num_zero])) term
        handle Conv.UNCHANGED => Thm.REFL term
      val original_reduction = reduce original_word
      val indexed_reduction = reduce target_right
      val bridge = Thm.TRANS original_reduction
        (Thm.TRANS (Thm.SYM indexed_words) (Thm.SYM indexed_reduction))
      val exact = profile "string-contextual(unit-inv-trans)"
        (fn () => Thm.TRANS unit_inv bridge) ()
      val _ = Term.aconv (Thm.concl exact) target orelse
        raise ERR "indexed_unit_inv_at" "target mismatch"
    in
      exact
    end

  fun indexed_proof fact target =
    if Term.aconv (Thm.concl fact) target then fact
    else
      let val symmetric = Thm.SYM fact in
        if Term.aconv (Thm.concl symmetric) target then symmetric
        else
          indexed_char_clause fact target
          handle Feedback.HOL_ERR _ =>
            indexed_unit_inv_at fact target
            handle Feedback.HOL_ERR _ =>
              Thm.SYM (indexed_unit_inv_at fact
                (boolSyntax.mk_eq
                  (boolSyntax.rhs target, boolSyntax.lhs target)))
      end

  fun first_indexed_proof [] target =
        raise ERR "first_indexed_proof" "no matching index fact"
    | first_indexed_proof (fact :: facts) target =
        indexed_proof fact target
        handle Feedback.HOL_ERR _ =>
          first_indexed_proof facts target

  (* Contextual rung: the recorded conclusion follows from the assertion
     context by simplification with the shared string-theory rule sets.
     Callers order this after the rewrite and theory rungs. *)
  fun string_contextual_with check_context index_metis index_cache
      context current_target =
    let
      val positions = profile "string-contextual(positions)"
        (fn () =>
          distinct_numerals dest_seq_position_numeral current_target) ()
      val char_index_rewrites = [
        smtstringz3Theory.char_num_of_int,
        smtstringz3Theory.char_seq_unit_at,
        smtstringz3Theory.char_seq_unit_inv
      ]
    in
      if not (List.null positions) then
        let
          val () = check_context context
          val index_facts = profile "string-contextual(index-facts)"
            (fn () => List.concat (List.map (fn numeral =>
              List.concat (List.map
                (fn rule =>
                  cached_contextual_index_facts
                    index_cache index_metis context numeral rule)
                contextual_index_rules)) positions)) ()
        in
          profile "string-contextual(indexed-proof)"
            (fn () => first_indexed_proof index_facts current_target) ()
        end
      else
        let
          val (context, equations) =
            SmtSeqEquations.prepare_context context current_target
          val () = check_context context
        in
          Tactical.TAC_PROOF ((context, current_target),
            Tactical.THEN
              (contextual_forward context,
               Tactical.ORELSE
                 (bossLib.ASM_SIMP_TAC boolSimps.bool_ss char_index_rewrites,
                  Tactical.ORELSE
                    (bossLib.ASM_SIMP_TAC
                       (simpLib.++ (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
                       [smtstringz3Theory.char_word18_n2w_w2n],
                     bossLib.ASM_SIMP_TAC
                       (simpLib.++ (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
                       contextual_normalizations))))
          handle failure as Feedback.HOL_ERR _ =>
            (profile "string-contextual(word-equations)" equations ()
             handle Feedback.HOL_ERR _ => raise failure)
        end
    end

  fun string_contextual_with_admission (admission as {check,...})
      index_cache context target =
    let
      fun check_context context = profile "string-contextual(check-context)"
        (List.app (check "contextual" SmtResource.dag_nodes_up_to)) context
    in
      with_string_dag_budget_using admission "contextual"
        (string_contextual_with check_context
          (fn goal => bossLib.METIS_TAC [] goal) index_cache context) target
    end

  fun string_contextual_rung_cached observe index_cache context target =
    let
      fun recover () =
        let
          val rules = SmtSharedSimp.rules
            (simpLib.++
               (simpLib.++ (bossLib.srw_ss (), intSimps.INT_REDUCE_ss),
                simpLib.rewrites contextual_normalizations))
          (* A normalized assertion may carry a temporary hypothesis.
             Its indexed facts belong only to this prover invocation. *)
          fun index_metis goal context =
            profile "string-contextual(index-premise-metis-limit)"
              (with_metis_limit (bossLib.METIS_TAC [] goal)) context
          fun prove context target =
            string_contextual_with (fn _ => ()) index_metis
              (new_contextual_index_cache ()) context target
        in
          profile "string-contextual(after-budget-refusal)"
            (SmtSharedSimp.after_budget_refusal rules context prove) target
        end
    in
      string_budget_rung observe
        (fn admission => string_contextual_with_admission admission
          index_cache context target) recover
    end

  fun string_contextual_rung context target =
    string_contextual_rung_cached (fn prove => prove)
      (new_contextual_index_cache ()) context target

  fun string_contextual_prove context target =
    let val rung = string_contextual_rung context target in
      case rung SmtResource.Budgeted of
        SOME theorem => theorem
      | NONE => SmtResource.resume_rung rung
    end

  fun rewrite_simp_prove t =
    simpLib.SIMP_PROVE
      (simpLib.++ (bossLib.srw_ss(), intSimps.INT_REDUCE_ss))
      rewrite_normalizations t
    handle Feedback.HOL_ERR _ =>
      raise ERR "rewrite_simp_prove"
        "string rewrite normalization did not close the conclusion"

  val regex_rewrite_names =
    const_name_set
      (smtstring_consts "smtstring"
         ["reglan_to_re", "reglan_none", "reglan_all", "reglan_allchar",
          "reglan_concat", "reglan_union", "reglan_inter", "reglan_diff",
          "reglan_comp", "reglan_star", "reglan_plus", "reglan_opt",
          "reglan_range", "reglan_power", "reglan_loop"])

  fun has_regex_rewrite_term t = mentions_any regex_rewrite_names t

  (* Evaluation unfolds an open term as a tree, so it is started only on a
     closed one. *)
  fun closed_eval_prove t =
    if not (SmtReplayImport.has_free_variables_dag t) then
      ground_eval_prove t
    else
      raise ERR "ground_eval_prove"
        "ground evaluation requires a closed conclusion"

  val regex_string_evaluators =
    const_name_set (smtstring_consts "smtstring"
      ["smtstr_indexof_re", "smtstr_replace_re", "smtstr_replace_re_all"])

  fun rewrite_evaluation_prove t =
    if has_regex_rewrite_term t andalso not (is_regex_goal t) andalso
       not (mentions_any regex_string_evaluators t) then
      (* Regex constructor equalities are normalized structurally.  Sending
         them through CBV unfolds the derivative engine unnecessarily. *)
      rewrite_simp_prove t
    else closed_eval_prove t

  (* The clauses that evaluate the Boolean connectives of a term whose
     parts are evaluated *)
  val connective_clauses =
    Drule.CONJUNCTS boolTheory.NOT_CLAUSES @
    List.concat (List.map (Drule.CONJUNCTS o Drule.SPEC_ALL)
      [boolTheory.AND_CLAUSES, boolTheory.OR_CLAUSES,
       boolTheory.IMP_CLAUSES, boolTheory.EQ_CLAUSES,
       boolTheory.COND_CLAUSES])

  (* The equal operands of a normalized proposition can be separate DAGs. *)
  fun reflexive_connective t =
    let
      val (left, right) = boolSyntax.dest_eq t
      val equality =
        if Portable.pointer_eq (left, right) then Thm.REFL left
        else SmtReplayTermBridge.nodewise_equality left right
    in Drule.EQT_INTRO equality end

  val connective_conv =
    Conv.FIRST_CONV
      (reflexive_connective :: List.map Conv.REWR_CONV connective_clauses)

  (* Every equation between strings in [t] in normal form, then the
     Boolean connectives: enough where only concatenation matters, with
     each shared subterm rewritten once. *)
  fun word_normalization_prove t =
    let
      val _ = mentions_any symbolic_concat_names t orelse
        raise ERR "word_normalization_prove" "no concatenation"
      fun equation u =
        if boolSyntax.is_eq u andalso
           Term.type_of (boolSyntax.lhs u) = string_ty
        then Lib.total SmtSeqEquations.normal_conv u
        else NONE
      val normalized =
        case SmtReplayCanon.rewrite_shared
               {whole = fn _ => NONE, node = equation} t of
          SOME theorem => theorem
        | NONE => raise ERR "word_normalization_prove" "no equation"
      val normal = boolSyntax.rhs (Thm.concl normalized)
      val evaluated =
        SmtReplayCanon.rewrite_shared
          {whole = fn _ => NONE, node = Lib.total connective_conv} normal
    in
      Drule.EQT_ELIM
        (case evaluated of
           SOME theorem => Thm.TRANS normalized theorem
         | NONE => normalized)
    end

  (* The ordering is intentional and mirrors `string_prove`: executable
     evaluation precedes the small, named normalization set above. *)
  fun string_rewrite_prove_with guard symbolic t =
    if (case Lib.total boolSyntax.dest_eq t of
          SOME (left, right) => Term.aconv left right
        | NONE => false) then
      let val (left, _) = boolSyntax.dest_eq t in Thm.REFL left end
    else if not (has_string_theory_term t) then
      (* Family admission must precede the String-specific size gate.  A
         large word-only rewrite belongs to the later BV rungs and must not
         be rejected under a String resource diagnostic. *)
      raise ERR "string_rewrite_prove" "no Unicode-string term"
    else
      guard (fn t =>
        (* E1(a): executable evaluation is complete for closed String/regex
           constructor equalities (and structural regex constructors). *)
        SmtResource.or_else (fn () =>
        profile "string-rewrite(1)(ground-eval)"
          rewrite_evaluation_prove t)
          (fn () =>
         SmtResource.or_else (fn () =>
         profile "string-rewrite(2)(word-equations)"
           word_normalization_prove t)
           (fn () =>
         (* E1(b): the named semantic String normalization family is general
            for its rewrite set and fails loudly outside it. *)
         profile "string-rewrite(3)(normalization)"
           rewrite_simp_prove t))
        handle Feedback.HOL_ERR holerr =>
         SmtResource.or_else (fn () =>
          symbolic t)
            (fn () =>
             (* Preserve the established unsupported-shape boundary when
                neither rewrite procedure applies. *)
             raise Feedback.HOL_ERR holerr)) t

  (* The same bounded symbolic search that String th-lemmas use closes
     solver rewrite nodes involving concat/prefix/suffix/contains. *)
  fun rewrite_symbolic prove t =
    profile "string-rewrite(4)(symbolic)" prove t

  fun string_rewrite_prove t =
    string_rewrite_prove_with (with_string_budget "rewrite")
      (rewrite_symbolic symbolic_string_prove) t

  (* [string_rewrite_prove] without its symbolic search, for a caller that
     hands what remains to the general step prover, which searches. *)
  fun no_search _ =
    raise ERR "string_rewrite" "no rewrite closed the conclusion"

  fun string_rewrite_evaluation_prove t =
    string_rewrite_prove_with (with_string_budget "rewrite") no_search t

  (* Keep the old rewrite and contextual order at the caller. The shared
     normal form is used only after this String rewrite exhausted its own
     admission, and its unsuccessful retry keeps the original diagnostic. *)
  fun rewrite_rung_with (symbolic, unbounded_symbolic) t =
    let
      exception BudgetRefused of exn
      val refusal = ref (NONE : exn option)
      fun admitting prove target =
        let
          fun work goal =
            ((SmtResource.check_nodes "rewrite" SmtResource.term_nodes_up_to
                maximum_nodes goal)
             handle error as Feedback.HOL_ERR _ => raise BudgetRefused error;
             prove goal)
        in
          case SmtResource.try_resource_step_time "String" "rewrite"
            work target of
              SOME theorem => theorem
            | NONE =>
                (SmtResource.raise_step_time_limit "String" "rewrite"
                  (SmtResource.max_step_time_for "String")
                 handle error as Feedback.HOL_ERR _ => raise BudgetRefused error)
        end
      fun prove_unbounded _ target =
        string_rewrite_prove_with (fn prove => prove) unbounded_symbolic
          target
      fun shared () =
        let
          val rules = SmtSharedSimp.rules
            (simpLib.++
               (simpLib.++ (bossLib.srw_ss (), intSimps.INT_REDUCE_ss),
                simpLib.rewrites rewrite_normalizations))
        in SmtSharedSimp.on_normal_form rules [] prove_unbounded t end
    in
      fn SmtResource.Budgeted =>
           (SOME (string_rewrite_prove_with admitting symbolic t)
            handle BudgetRefused error => (refusal := SOME error; NONE))
       | SmtResource.Unbudgeted =>
           (SOME (shared ()) handle error as Feedback.HOL_ERR _ =>
             raise Option.getOpt (!refusal,error))
    end

  val string_rewrite_rung =
    rewrite_rung_with
      (rewrite_symbolic symbolic_string_core,
       rewrite_symbolic (symbolic_string_prove_with Lib.I
                           prove_symbolic_lemmas))

  (* A literal piece of a concatenation can settle a containment. *)
  fun contains_piece_prove t =
    Drule.EQT_ELIM
      (Conv.THENC
         (Rewrite.PURE_REWRITE_CONV [smtstringTheory.smtstr_contains_concat],
          Conv.THENC
            (evaluate_closed_conv ground_eval_conv,
             Rewrite.REWRITE_CONV [])) t)
    handle Conv.UNCHANGED =>
      raise ERR "contains_piece_prove" "no literal piece settles it"

  (* CBV decides the closed executable String fragment. *)
  fun evaluate_string arith_prove t =
    SmtResource.or_else (fn () =>
      profile "string(1)(ground-eval)" closed_eval_prove t)
      (fn () =>
       (* Length normalization followed by the supplied arithmetic
          procedure is general for the selected length family. *)
       SmtResource.or_else (fn () =>
         profile "string(2)(length-arith)" (length_arith_prove arith_prove) t)
         (fn () =>
          profile "string(2a)(contains-piece)" contains_piece_prove t))

  (* The symbolic sub-ladder is general for selected concat, prefix, suffix
     and contains clauses, the regex one for selected membership and
     aut.accept clauses, each with loud refusal. *)
  fun search_string core t =
    let
      fun symbolic () = profile "string(3)(symbolic)" core t
    in
      if not (is_regex_goal t) then symbolic ()
      else SmtResource.or_else symbolic (fn () =>
        profile "string(4)(regex-side-conditions)" regex_side_conditions t)
    end

  fun string_prove_canonical arith_prove t =
    let val () = check_seq_type t in
      SmtResource.or_else (fn () => SmtLawMatch.string_implication t)
        (fn () =>
           SmtResource.or_else
             (fn () => SmtSeqEquations.with_split
               (fn target =>
                  SmtResource.or_else
                    (fn () => evaluate_string arith_prove target)
                    (fn () => search_string symbolic_string_core target)) t)
             (fn () => profile "string(5)(unsupported)" (unsupported "seq") t))
    end

  (* Normalize the solver's 'seq_eq' equality alias, then orient every
     equality before selecting a prover rung.  Both conversions prove their
     equivalences. *)
  fun canonical_conv target =
    let
      val seq_equality = Conv.QCONV
        (Rewrite.PURE_REWRITE_CONV [smtstringz3Theory.seq_eq_def]) target
      val equality_target = boolSyntax.rhs (Thm.concl seq_equality)
      val orientation =
        if mentions_any
          (const_name_set
            (smtstring_consts "smtstringz3" ["aut_accept"]))
          equality_target then Thm.REFL equality_target
        else Conv.QCONV
          (Conv.TOP_DEPTH_CONV
            SmtReplayCanon.reorient_equality_conv) equality_target
      val canonical = boolSyntax.rhs (Thm.concl orientation)
      val _ = if Term.aconv equality_target canonical then ()
        else profile "string(entry)(equality-orientation)"
          (fn () => ()) ()
    in
      Thm.TRANS seq_equality orientation
    end

  val canonical_form = boolSyntax.rhs o Thm.concl o canonical_conv

  (* EQ_MP transports proofs of the canonical proposition to the exact
     target declared by the caller. *)
  fun with_canonical_target run target =
    with_string_budget "replay" (fn target =>
      let
        val normalization = canonical_conv target
        val canonical = boolSyntax.rhs (Thm.concl normalization)
      in
        run (canonical, fn proof => Thm.EQ_MP (Thm.SYM normalization) proof)
      end) target

  fun on_canonical_target prove =
    with_canonical_target (fn (canonical, back) => back (prove canonical))

  fun string_prove arith_prove =
    on_canonical_target (string_prove_canonical arith_prove)

  (* The methods for a general proof step, the bounded searches apart so
     that the caller runs them once, after every cheaper method. *)
  val string_step_rewrite_rung = rewrite_rung_with (no_search, no_search)

  fun string_step_evaluation_rung arith_prove t =
    SmtResource.budget_rung (fn () =>
      SmtResource.or_else (fn () => regex_prove arith_prove t)
        (fn () => on_canonical_target (fn u =>
          (check_seq_type u; evaluate_string arith_prove u)) t))

  val occurrence_names =
    const_name_set
      (smtstring_consts "smtstring"
         ["smtstr_prefixof", "smtstr_suffixof", "smtstr_contains"])

  (* Whether the conclusion of [t], under its quantifiers and premises,
     states that one string occurs in another. *)
  fun states_occurrence t =
    let
      fun occurs atom =
        is_named_const occurrence_names (#1 (boolSyntax.strip_comb atom))
      fun descend term =
        if Term.is_comb term andalso
           Term.same_const (Term.rator term) boolSyntax.universal andalso
           Term.is_abs (Term.rand term) then
          descend (#2 (SmtResource.term_binder_under false (Term.rand term)))
        else
          case Lib.total boolSyntax.dest_imp_only term of
            SOME (_, conclusion) => descend conclusion
          | NONE =>
              case Lib.total boolSyntax.dest_eq term of
                SOME (left, right) =>
                  boolSyntax.Teq right andalso occurs left orelse
                  boolSyntax.Teq left andalso occurs right
              | NONE => occurs term
    in descend t end

  (* The occurrence shortcut and the symbolic search share each canonical
     lemma query.  Breached searches are revisited by the caller's ladder
     after the other first attempts. *)
  fun step_searches () =
    let
      datatype outcome = Finished of Thm.thm Exn.result | Waiting
      val order = SmtSkeletonProve.new_semantic_order ()
      val normalized = ref (Redblackmap.mkDict order)
      val tried = ref (Redblackmap.mkDict order)
      val pending = ref []
      val deferred = ERR "step_searches" "symbolic lemma search deferred"
      fun remember u result =
        tried := Redblackmap.insert (!tried, u, result)
      fun attempt run = Exn.Res (run ())
        handle error as Feedback.HOL_ERR detail =>
          if SmtResource.is_limit detail then raise error
          else Exn.Exn error
      fun run_cached u run =
        case attempt run of
          Exn.Res NONE => NONE
        | Exn.Res (SOME proof) =>
            (remember u (Finished (Exn.Res proof)); SOME proof)
        | Exn.Exn error => (remember u (Finished (Exn.Exn error)); raise error)
      fun normalize u =
        case Redblackmap.peek (!normalized, u) of
          SOME query => query
        | NONE =>
            let val query = alias_metis_target u in
              normalized := Redblackmap.insert (!normalized, u, query);
              query
            end
      fun lemmas finish u =
        let val (query, back) = normalize u in
          case Redblackmap.peek (!tried, query) of
            SOME (Finished result) => back (Exn.release result)
          | SOME Waiting => raise deferred
          | NONE =>
              let
                val prove = HOLFlags.with_flags [(metisTools.metis_trace, 0)]
                  (metisLib.METIS_PROVE symbolic_lemmas)
                fun run budget = SmtResource.metis_rung prove query budget
                (* The deferred rung owns this breach.  The enclosing string
                   search can continue with its other methods. *)
                fun bounded () = SmtResource.scoped_rung (fn _ => NONE)
                  (fn () => run SmtResource.Budgeted) SmtResource.Budgeted
              in
                case run_cached query bounded of
                  SOME proof => back proof
                | NONE =>
                    (remember query Waiting;
                     pending := (fn () => Option.map (finish o back)
                       (run_cached query (fn () => run SmtResource.Unbudgeted)))
                       :: !pending;
                     raise deferred)
              end
        end
      fun on_step method (target, back : Thm.thm -> Thm.thm) =
        with_canonical_target (fn (canonical, restore) =>
          let
            val () = check_seq_type canonical
            val finish = back o restore
          in finish (method (lemmas finish) canonical) end) target
      fun retry_all [] error = raise error
        | retry_all (next :: rest) _ =
            case attempt next of
              Exn.Res result => result
            | Exn.Exn error => retry_all rest error
      fun retry budget =
        case (!pending, budget) of
          ([], _) => raise ERR "step_searches" "no deferred lemma search"
        | (_, SmtResource.Budgeted) =>
            (SmtResource.budget_breached (); NONE)
        | (rungs, SmtResource.Unbudgeted) =>
            retry_all (List.rev rungs) deferred
      fun search target = SmtResource.steering_rung_keep_error (fn () =>
        on_step (fn lemmas => search_string (symbolic_string_prove_with
          (with_string_budget "symbolic") lemmas)) target)
    in
      {lemmas = on_step Lib.I, search = search, retry = retry}
    end

  (* Z3 shares each tail of its bitwise comparison through proof lets.
     Parsing expands those lets, so compact the Boolean recurrence
     top-down before bit-blasting to keep the checked term linear.
     ((~d /\ c) \/ (~d /\ r) \/ (c /\ r)) = ((c /\ ~d) \/ ((c = d) /\ r)). *)
  val compact_char_compare = HolSmtTheory.compact_char_compare

  val char_word_expansion_theorems =
    [smtstringz3Theory.char_bit_word18,
     smtstringz3Theory.char_is_digit_word18,
     smtstringz3Theory.char_le_word18,
     smtstringz3Theory.seq_nth_i_mod_2exp18,
     smtstringz3Theory.unicode_mod_2exp18_eq]

  val char_word_domain_ss =
    simpLib.++ (simpLib.empty_ss, numSimps.REDUCE_ss)

  fun theorem_rewrite_lhs theorem =
    let
      val (_, body) = boolSyntax.strip_forall (Thm.concl theorem)
      val equation =
        if boolSyntax.is_imp body then Lib.snd (boolSyntax.dest_imp body)
        else body
    in
      Lib.fst (boolSyntax.dest_eq equation)
    end

  fun char_theorem_applies_at theorem term =
    if Lib.can (Term.match_term (theorem_rewrite_lhs theorem)) term then
      let
        val rewritten = simpLib.SIMP_CONV char_word_domain_ss
          [theorem] term
      in
        not (Term.aconv term (boolSyntax.rhs (Thm.concl rewritten)))
      end
      handle Conv.UNCHANGED => false
    else false

  (* Exact, theorem-driven ownership boundary for the character expansion
     kit.  It recognizes only shapes to which one of the three checked
     word18 bridge theorems actually applies, including the raw
     [w2n c <= w2n d] order shape.  The walk visits each pointer-distinct
     subterm once and stops at the first one a theorem applies to. *)
  fun char_word_expansion_applies term =
    List.exists (fn theorem => char_theorem_applies_at theorem term)
      char_word_expansion_theorems

  fun char_word_expansion_domain target =
    SmtResource.exists_dag char_word_expansion_applies target

  (* A dispatcher can run before a legacy proof with different hypotheses.
     Its optional atom expansion retains the original admission budget. *)
  fun bounded_char_word_expansion_domain target =
    SmtResource.with_resource_step_time
      "String" "char-family-admission"
      (fn target =>
        let
          val maximum = SmtResource.scaled
            SmtResource.max_skeleton_replay_dag_nodes
          (* This admission walk is deliberately pointer-based.  Character
             expansion fixtures contain deeply shared Boolean structure; a
             structural [HOLset] lookup repeatedly compares that entire
             shared spine and can consume the step-time budget before the
             DAG cap is reached.  The resource metric is a physical-DAG
             bound, so pointer identity is the appropriate key here. *)
          val seen = new_pointer_seen ()
          fun loop _ [] = false
            | loop observed (term :: pending) =
                if seen term then
                  loop observed pending
                else
                  let
                    val observed = observed + 1
                    val () = SmtResource.check_effective_limit
                      "char-family-admission" maximum observed
                  in
                    if char_word_expansion_applies term then true
                    else
                      loop observed
                        (SmtResource.term_children term @ pending)
                  end
        in
          loop 0 [target]
        end) target

  fun compact_char_word_core_unbounded t =
    let
      val compacted =
        Conv.TRY_CONV
          (Conv.TOP_DEPTH_CONV
            (Conv.REWR_CONV compact_char_compare)) t
        handle Conv.UNCHANGED => Thm.REFL t
             | Feedback.HOL_ERR _ => Thm.REFL t
      val compacted_t = boolSyntax.rhs (Thm.concl compacted)
      val conditional_rewrites =
        [smtstringz3Theory.int_cond_weight_nonpositive,
         smtstringz3Theory.int_cond_weight_nonnegative,
         smtstringz3Theory.int_cond_weight_at_least,
         smtstringz3Theory.int_cond_weight_upper_endpoint,
         smtstringz3Theory.int_cond_weight_lower_endpoint]
      val simplifier =
        simpLib.++
          (simpLib.++ (bossLib.srw_ss(), wordsLib.WORD_BIT_EQ_ss),
           intSimps.INT_REDUCE_ss)
      val simplified =
        (simpLib.SIMP_CONV simplifier
           (integerTheory.int_ge :: char_word_expansion_theorems @
            conditional_rewrites) compacted_t
         handle Conv.UNCHANGED => Thm.REFL compacted_t)
      val simplified_t = boolSyntax.rhs (Thm.concl simplified)
      val endpoints =
        (simpLib.SIMP_CONV simplifier conditional_rewrites simplified_t
         handle Conv.UNCHANGED => Thm.REFL simplified_t)
    in
      Thm.TRANS compacted (Thm.TRANS simplified endpoints)
    end

  fun compact_char_word_core t =
    with_string_dag_budget "char-compaction"
      compact_char_word_core_unbounded t

  fun char_word_normalization_core_unbounded t =
    let
      val compacted =
        Conv.TRY_CONV
          (Conv.TOP_DEPTH_CONV
            (Conv.REWR_CONV compact_char_compare)) t
        handle Conv.UNCHANGED => Thm.REFL t
             | Feedback.HOL_ERR _ => Thm.REFL t
      val compacted_t = boolSyntax.rhs (Thm.concl compacted)
      val summed =
        Conv.TRY_CONV
          (Conv.ONCE_DEPTH_CONV
            (Conv.REWR_CONV smtstringz3Theory.char_bit_sum_18))
          compacted_t
        handle Conv.UNCHANGED => Thm.REFL compacted_t
             | Feedback.HOL_ERR _ => Thm.REFL compacted_t
      val summed_t = boolSyntax.rhs (Thm.concl summed)
      val simplified =
        (simpLib.SIMP_CONV
           (simpLib.++ (bossLib.srw_ss(), wordsLib.WORD_BIT_EQ_ss))
           char_word_expansion_theorems summed_t
         handle Conv.UNCHANGED => Thm.REFL summed_t)
      val normalized = Thm.TRANS compacted (Thm.TRANS summed simplified)
    in
      normalized
    end

  fun char_word_normalization_core t =
    with_string_dag_budget "char-normalization"
      char_word_normalization_core_unbounded t

  fun char_word_expansion_conv t =
    let
      val _ =
        if bounded_char_word_expansion_domain t then ()
        else raise ERR "char_word_expansion_conv"
          "term is outside the checked character expansion domain"
    in
      char_word_normalization_core t
    end

  fun char_normalize_and_prove normalize check target =
    let
      (* Compact before measuring the normalized word target. *)
      val normalized = normalize target
      val normalized_target = boolSyntax.rhs (Thm.concl normalized)
      val _ = check normalized_target
      val proved =
        SmtResource.or_else (fn () =>
          profile "char(1)(bitblast)"
            (fn t => Tactical.default_prover (t, Library.replay_BBLAST_TAC))
            normalized_target)
          (fn () =>
           profile "char(2)(unsupported)" (unsupported "char")
             normalized_target)
    in
      Thm.EQ_MP (Thm.SYM normalized) proved
    end

  fun char_prove_with_admission (admission as {within,check}) t =
    let val normalize = with_string_dag_budget_using admission
          "char-normalization" char_word_normalization_core_unbounded
    in
      within "char-bitblast" (char_normalize_and_prove normalize
        (check "char-bitblast" SmtResource.term_nodes_up_to)) t
    end

  fun char_prove t = char_prove_with_admission string_admission t

  fun char_prove_rung observe t =
    let
      fun recover () =
        let
          val rules = SmtSharedSimp.rules
            (simpLib.++ (boolSimps.bool_ss,
              simpLib.rewrites [compact_char_compare]))
        in
          profile "char(after-budget-refusal)"
            (SmtSharedSimp.after_budget_refusal rules []
              (fn _ => char_normalize_and_prove
                char_word_normalization_core_unbounded (fn _ => ()))) t
        end
    in
      string_budget_rung observe
        (fn admission => char_prove_with_admission admission t) recover
    end

end
