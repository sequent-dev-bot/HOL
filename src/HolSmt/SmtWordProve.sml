(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtWordProve :> SmtWordProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtWordProve"

  fun profile name f x =
    Profile.profile_with_exn_name name f x

  local
    open wordsSyntax
    val blasted =
      [n2w_tm, word_add_tm, word_sub_tm, word_2comp_tm, word_mul_tm,
       word_and_tm, word_or_tm, word_xor_tm, word_1comp_tm, word_nand_tm,
       word_nor_tm, word_xnor_tm, word_lsl_tm, word_lsr_tm, word_asr_tm,
       word_ror_tm, word_rol_tm, word_lsl_bv_tm, word_lsr_bv_tm,
       word_asr_bv_tm, word_ror_bv_tm, word_rol_bv_tm, word_lt_tm,
       word_le_tm, word_gt_tm, word_ge_tm, word_lo_tm, word_ls_tm,
       word_hi_tm, word_hs_tm, word_msb_tm, word_lsb_tm, word_bit_tm,
       word_extract_tm, word_bits_tm, word_slice_tm, w2w_tm, sw2sw_tm,
       word_concat_tm, word_join_tm, word_reduce_tm, word_replicate_tm,
       word_reverse_tm]
  in
    fun decides t =
      let val head = #1 (boolSyntax.strip_comb t) in
        List.exists (Term.same_const head) blasted
      end
  end

  fun has_word_atom tm =
    let
      exception Found
      val has_binder = ref false
      fun inspect term =
        if Library.type_contains_word (Term.type_of term) then raise Found
        else ()
      (* Inspect exposed types first. If a body is needed, open it only
         through the binder admission used by the word proof methods. *)
      fun exposed depth term =
        if Term.is_abs term then (has_binder := true; [])
        else SmtResource.term_children_under (depth > 0) term
      fun within _ = true
    in
      (SmtResource.walk_dag exposed inspect within tm;
       if !has_binder then
         ignore (SmtResource.walk_dag (fn _ => SmtSkeletonProve.term_children)
           inspect within tm)
       else ();
       false)
      handle Found => true
    end

  fun require_bv_family function_name target =
    if has_word_atom target then ()
    else raise ERR function_name "goal is outside the bit-vector family"

  (* A BV method among several: in the first pass its own size and time
     limits steer the current rung. A worker timeout retains its diagnostic
     without recording a breach of this envelope. *)
  fun bv_resource_prove_after_admission_using measure case_id prove target =
    case SmtResource.current_budget () of
      SmtResource.Unbudgeted => prove target
    | SmtResource.Budgeted =>
        let
          fun work target =
            let
              val maximum = SmtResource.max_bv_replay_term_nodes
              val _ = SmtResource.check_nodes case_id measure maximum target
                handle e as Feedback.HOL_ERR _ =>
                  (SmtResource.budget_breached (); raise e)
            in prove target end
        in
          case SmtResource.try_resource_step_time "BitVector" case_id
                 work target of
            SOME theorem => theorem
          | NONE =>
              (SmtResource.budget_breached ();
               SmtResource.raise_step_time_limit "BitVector" case_id
                 (SmtResource.max_step_time_for "BitVector"))
        end

  val bv_resource_prove_after_admission =
    bv_resource_prove_after_admission_using SmtResource.term_nodes_up_to

  val bv_dag_resource_prove_after_admission =
    bv_resource_prove_after_admission_using SmtResource.dag_nodes_up_to

  fun bv_resource_prove case_id prove target =
    (require_bv_family case_id target;
     bv_resource_prove_after_admission case_id prove target)

  (* Whether a conditional may stay as [operand] of [head]: BBLAST reads the
     application, and the conditional either is a truth value or can be
     named (see [name_conditionals]). *)
  fun bblast_reads application head operand =
    let
      fun word_or_bool tm =
        Term.type_of tm = Type.bool orelse
        wordsSyntax.is_word_type (Term.type_of tm)
    in
      Term.is_const head andalso
      let val {Thy, Name, ...} = Term.dest_thy_const head
      in
        if Thy = "list" andalso Name = "CONS" then
          Term.type_of operand = Type.bool
        else
          word_or_bool operand andalso word_or_bool application andalso
          (Thy = "words" orelse Thy = "fcp" orelse
           List.exists (Term.same_const head)
             [boolSyntax.conjunction, boolSyntax.disjunction,
              boolSyntax.negation, boolSyntax.implication,
              boolSyntax.equality])
      end
    end

  (* The condition on which to split [tm]: that of a conditional function
     being applied, or of an argument BBLAST would not read. *)
  fun unread_condition tm =
    let
      val (head, arguments) = boolSyntax.strip_comb tm
      fun condition conditional = #1 (boolSyntax.dest_cond conditional)
    in
      if Term.same_const head boolSyntax.conditional then
        if List.length arguments > 3 then SOME (List.hd arguments) else NONE
      else
        Option.map condition
          (List.find (fn argument =>
             boolSyntax.is_cond argument andalso
             not (bblast_reads tm head argument)) arguments)
    end

  (* Takes a conditional on a condition whose [value], |- c = T or |- c = F,
     is known to the branch of [clause]. *)
  fun chosen (value, clause) =
    Conv.THENC
      (Conv.RATOR_CONV (Conv.RATOR_CONV (Conv.RAND_CONV
         (Conv.REWR_CONV value))),
       Conv.REWR_CONV clause)

  (* [decided] pairs each condition assumed on the path with the conversion
     that takes a conditional on it to the branch chosen. *)
  fun branch_of decided tm =
    case Lib.total boolSyntax.dest_cond tm of
      NONE => Thm.REFL tm
    | SOME (condition, _, _) =>
        case List.find (Term.aconv condition o Lib.fst) decided of
          NONE => Thm.REFL tm
        | SOME (_, choose) =>
            let val chosen = choose tm
            in Thm.TRANS chosen
                 (branch_of decided (boolSyntax.rhs (Thm.concl chosen)))
            end

  (* [branch_of] on an application: its function part and its arguments. *)
  fun apply_decided decided tm =
    let
      val chosen = branch_of decided tm
      val tm' = boolSyntax.rhs (Thm.concl chosen)
    in
      if Term.is_comb tm' andalso not (boolSyntax.is_cond tm') then
        Thm.TRANS chosen
          (Thm.MK_COMB (apply_decided decided (Term.rator tm'),
                        branch_of decided (Term.rand tm')))
      else chosen
    end

  (* |- tm = if c then .. else .., until no argument needs splitting.  A
     condition is split once on each path. *)
  fun split decided tm =
    case unread_condition tm of
      NONE => NONE
    | SOME condition =>
        let
          fun case_of (hypothesis, introduce, clause) =
            let
              val choose =
                chosen (introduce (Thm.ASSUME hypothesis), clause)
              val decided = (condition, choose) :: decided
              val resolved = apply_decided decided tm
              val result =
                case split decided (boolSyntax.rhs (Thm.concl resolved)) of
                  NONE => resolved
                | SOME further => Thm.TRANS resolved further
            in (result, choose) end
          val clauses = Drule.SPEC_ALL boolTheory.COND_CLAUSES
          val (yes, choose_yes) =
            case_of (condition, Drule.EQT_INTRO, Thm.CONJUNCT1 clauses)
          val (no, choose_no) =
            case_of (boolSyntax.mk_neg condition, Drule.EQF_INTRO,
                     Thm.CONJUNCT2 clauses)
          val lifted = boolSyntax.mk_cond
            (condition, boolSyntax.rhs (Thm.concl yes),
             boolSyntax.rhs (Thm.concl no))
          fun joined (result, choose) =
            Thm.TRANS result (Thm.SYM (choose lifted))
        in
          SOME (Thm.DISJ_CASES
            (Thm.SPEC condition boolTheory.EXCLUDED_MIDDLE)
            (joined (yes, choose_yes)) (joined (no, choose_no)))
        end

  datatype name_constraint =
      Alias of Term.term
    | Conditional of Term.term * Term.term * Term.term

  fun native_word_tree target =
    let val limit = SmtResource.max_bv_replay_term_nodes
    in SmtResource.term_nodes_up_to limit target <= limit end

  fun require_native_tree caller target =
    if native_word_tree target then ()
    else raise ERR caller "unfolded term exceeds native word admission"

  exception NoWordNames

  (* Keep theory arguments opaque to the name inventory. A repeated
     long Boolean guard has one definition, even when both branches of
     a named word conditional refer to it. *)
  fun name_word_circuit name_conditionals tm =
    let
      val (binders, body) =
        if boolSyntax.is_forall tm then
          (SmtResource.admit_quantified_word_tree "name_word_circuit" tm;
           boolSyntax.strip_forall tm)
        else ([], tm)
      val source_seen = SmtReplayCanon.new_pointer_table ()
      val eligibility = SmtReplayCanon.new_pointer_table ()
      val has_alias = ref false
      val has_word_conditional = ref false
      fun scalar term = Term.type_of term = Type.bool orelse
        wordsSyntax.is_word_type (Term.type_of term)
      fun compound term = Term.is_comb term andalso
        not (wordsSyntax.is_word_literal term)
      fun word_conditional term =
        name_conditionals andalso boolSyntax.is_cond term andalso
        wordsSyntax.is_word_type (Term.type_of term)
      fun record term =
        if Term.is_comb term then
          if SmtPointerTable.mark source_seen term then
            (if not (!has_word_conditional) andalso word_conditional term
             then has_word_conditional := true else ();
             record (Term.rator term);
             record (Term.rand term))
          else ignore (SmtPointerTable.memo eligibility term (fn () =>
            let
              val eligible = compound term andalso scalar term andalso
                List.exists compound (#2 (boolSyntax.strip_comb term))
              val () = if eligible then has_alias := true else ()
            in eligible end))
        else ()
      val _ = record body
      (* No alias or word conditional needs a name, so there is no need
         to traverse the inputs again or build a substitution. *)
      val _ =
        if not (!has_alias orelse !has_word_conditional)
        then raise NoWordNames
        else ()
      val visited = SmtReplayCanon.new_pointer_table ()
      val physical_names = SmtReplayCanon.new_pointer_table ()
      val named = ref ([] : (Term.term * Term.term * name_constraint) list)
      val index = SmtResource.new_bounded_term_index_with_types
        {admit_binder=fn _ => false, intern_type=NONE} Array.maxLen
      val names = ref (Redblackmap.mkDict Int.compare)
      fun name_of term constraint =
        SmtPointerTable.memo physical_names term (fn () =>
          let
            fun fresh () =
              let val name = Term.genvar (Term.type_of term)
              in named := (term,name,constraint) :: !named; name end
          in
            case index term of
              NONE => fresh ()
            | SOME identity =>
                (case Redblackmap.peek (!names,identity) of
                   SOME name => name
                 | NONE =>
                     let val name = fresh ()
                     in names := Redblackmap.insert (!names,identity,name);
                        name end)
          end)
      fun visit term =
        SmtPointerTable.memo visited term (fn () =>
          if not (compound term) then term
          else if word_conditional term then
            let
              val (condition,yes,no) = boolSyntax.dest_cond term
              val guard = visit condition
              val guard =
                if compound guard then name_of condition (Alias guard)
                else guard
            in name_of term (Conditional (guard,visit yes,visit no)) end
          else
            let
              val (operator,operand) = Term.dest_comb term
              val left = visit operator
              val right = visit operand
              val below =
                if Portable.pointer_eq (operator,left) andalso
                   Portable.pointer_eq (operand,right)
                then term else Term.mk_comb (left,right)
              val shared = SmtPointerTable.lookup eligibility term = SOME true
            in
              if shared then name_of term (Alias below) else below
            end)
      val renamed = visit body
      fun condition_cases (name,condition,yes,no) =
        boolSyntax.mk_conj
          (boolSyntax.mk_imp (condition, boolSyntax.mk_eq (name,yes)),
           boolSyntax.mk_imp
             (boolSyntax.mk_neg condition, boolSyntax.mk_eq (name,no)))
      fun definition (_,name,Alias below) = boolSyntax.mk_eq (name,below)
        | definition (_,name,Conditional (condition,yes,no)) =
            condition_cases (name,condition,yes,no)
      fun constructor_proof (source,_,Alias _) = Thm.REFL source
        | constructor_proof (source,_,Conditional _) =
            let
              val (condition,_,_) = boolSyntax.dest_cond source
              val clauses = Drule.SPEC_ALL boolTheory.COND_CLAUSES
              fun case_holds (hypothesis,introduce,clause) =
                Thm.DISCH hypothesis
                  (chosen (introduce (Thm.ASSUME hypothesis),clause) source)
            in Thm.CONJ
              (case_holds (condition,Drule.EQT_INTRO,Thm.CONJUNCT1 clauses))
              (case_holds (boolSyntax.mk_neg condition,Drule.EQF_INTRO,
                           Thm.CONJUNCT2 clauses))
            end
    in
      if List.null (!named) then NONE
      else
        let
          val names = List.rev (!named)
          val goal = boolSyntax.mk_imp
            (SmtCircuitSat.balanced_conjunction_term
              (List.map definition names),renamed)
          val substitutions = List.map (fn (source,name,_) =>
            {redex=name,residue=source}) names
          (* Every name is replaced by its original representative at
             once. The proof template and definitions contain no expanded
             copies of the shared source. *)
          fun justify theorem =
            let
              val instantiated = Thm.INST substitutions theorem
              val (antecedent, _) =
                boolSyntax.dest_imp (Thm.concl instantiated)
              val definitions = SmtCircuitSat.balanced_conjunction
                (List.map constructor_proof names)
              val supplied = SmtSkeletonProve.exact_conclusion
                antecedent definitions
              val closed = List.foldr (Lib.uncurry Thm.GEN)
                (Thm.MP instantiated supplied) binders
            in SmtSkeletonProve.exact_conclusion tm closed end
        in SOME (goal,justify) end
    end
    handle NoWordNames => NONE

  fun prove_with_shared_names prove target =
    case name_word_circuit false target of
      NONE => prove target
    | SOME (named,justify) => justify (prove named)

  fun expose_conditionals prove tm =
    if not (SmtResource.exists_dag boolSyntax.is_cond tm) then
      prove_with_shared_names prove tm
    else
      let
        val lifting = SmtReplayCanon.rewrite_shared
          {whole = fn _ => NONE, node = split []} tm
        val lifted =
          case lifting of
            NONE => tm
          | SOME equation => boolSyntax.rhs (Thm.concl equation)
        val theorem =
          case name_word_circuit true lifted of
            NONE => prove lifted
          | SOME (goal, justify) => justify (prove goal)
      in
        case lifting of
          NONE => theorem
        | SOME equation => Thm.EQ_MP (Thm.SYM equation) theorem
      end

  val bv_th_lemma_prove_raw =
  let
    val converter = Library.contain_sat (blastLib.BBLAST_CONV_WITH_PROFILES
      (profile "th_lemma[bv](3)(COND_BBLAST:WORD_SIMP_CONV)"
         WordCancelLiteral.WORD_SIMP_CONV)
      (profile "th_lemma[bv](3)(COND_BBLAST:BIT_TAUT_CONV)"))
    (* BBLAST_CONV looks for no counterexample, so declining is cheap and
       silent. *)
    fun prove t =
      (require_native_tree "bv-th-lemma" t;
       Drule.EQT_ELIM (Conv.QCONV converter t))
  in
    profile "th_lemma[bv](3)(COND_BBLAST)" (expose_conditionals prove)
  end

  fun prove_abstractly prove atoms target =
    case atoms of [] => prove target
    | _ => Library.prove_abstracting_atoms_with
        {native_fallback=false} prove atoms target

  local
    (* Evaluation needs the actual integer argument of the cast.  Walk
       the graph and settle a cast as soon as its value is known. *)
    fun evaluate_i2w term =
      if integer_wordSyntax.is_i2w term andalso
         not (SmtReplayImport.has_free_variables_dag term) then
        Option.map SOME (Lib.total SmtReplayCanon.ground_evaluate_conv term)
      else NONE
    fun changed (SOME theorem) = theorem
      | changed NONE = raise Conv.UNCHANGED
    fun ground_casts term = changed (SmtReplayCanon.rewrite_shared
      {whole = evaluate_i2w, node = fn _ => NONE} term)
    val rules = SmtSharedSimp.rules (simpLib.++
      (boolSimps.bool_ss, simpLib.rewrites
        [wordsTheory.word_compare_def, HolSmtTheory.word1_conditional_bits]))
    fun simplify term = changed (SmtSharedSimp.normal_form rules [] term)
    val normalize = Conv.THENC (ground_casts, simplify)
    val word1 = wordsSyntax.mk_word_type (fcpSyntax.mk_int_numeric_type 1)
    fun relevant term =
      wordsSyntax.is_word_compare term orelse
      integer_wordSyntax.is_i2w term orelse
      (boolSyntax.is_cond term andalso Term.type_of term = word1)
  in
    fun normalized_blast base target =
      let
        fun unchanged () =
          raise ERR "normalized_blast" "word normalization is unchanged"
        val theorem =
          if SmtResource.exists_dag relevant target then
            (normalize target handle Conv.UNCHANGED => unchanged ())
          else unchanged ()
        val residue = boolSyntax.rhs (Thm.concl theorem)
        fun admitted named =
          (require_native_tree "normalized_blast" named; base named)
        val proof =
          if native_word_tree residue then base residue
          else prove_with_shared_names admitted residue
      in Thm.EQ_MP (Thm.SYM theorem) proof
      end
  end

  fun bv_concat_schema_prove target =
    let
      val (left,_) = boolSyntax.dest_eq target
      val _ = wordsSyntax.is_word_type (Term.type_of left) orelse
        raise ERR "bv_concat_schema_prove" "equality is not over words"
      val seen = SmtReplayCanon.new_pointer_table ()
      val payloads = SmtReplayCanon.new_pointer_table ()
      val atoms = ref []
      fun payload term =
        if wordsSyntax.is_word_concat term then visit term
        else if not (wordsSyntax.is_word_literal term) andalso
                SmtPointerTable.mark payloads term then atoms := term :: !atoms
        else ()
      and visit term =
        if SmtPointerTable.mark seen term then
          if wordsSyntax.is_word_concat term then
            let val (left,right) = wordsSyntax.dest_word_concat term
            in payload left; payload right end
          else if Term.is_comb term then
            (visit (Term.rator term); visit (Term.rand term))
          else ()
        else ()
      val _ = visit target
      val _ = List.null (!atoms) andalso
        raise ERR "bv_concat_schema_prove"
          "no concatenation payload to abstract"
    in
      let
        fun blast named =
          (require_native_tree "bv_concat_schema_prove" named;
           Library.replay_BBLAST_PROVE named)
      in prove_abstractly (prove_with_shared_names blast) (!atoms) target end
    end

  fun ring_operation term =
    wordsSyntax.is_word_add term orelse wordsSyntax.is_word_sub term orelse
    wordsSyntax.is_word_mul term orelse wordsSyntax.is_word_2comp term

  (* Evaluate a few concrete assignments on the shared graph. Only a theorem
     of falsity for an instantiated source can stop further ring work. *)
  fun refutes_ring target =
    let
      val admission = SmtWordGraph.new_type_admission ()
      val (left,right) = boolSyntax.dest_eq target
      val lhs = SmtReplayImport.free_variables_dag left
      val rhs = SmtReplayImport.free_variables_dag right
      val variables = HOLset.listItems (HOLset.union (lhs,rhs))
      val independent = List.mapPartial (fn (side,other) =>
        HOLset.find (fn v => not (HOLset.member (other,v))) side)
        [(lhs,rhs),(rhs,lhs)]
      fun assign numeral variable =
        let
          val ty = Term.type_of variable
          val width = SmtWordGraph.word_width admission ty
          val value = wordsSyntax.mk_n2w
            (numSyntax.mk_numeral (numeral width),
             wordsSyntax.dest_word_type ty)
        in Thm.ASSUME (boolSyntax.mk_eq (variable,value)) end
      fun node tm =
        if ring_operation tm andalso
             List.all wordsSyntax.is_word_literal
               (#2 (boolSyntax.strip_comb tm))
           orelse boolSyntax.is_eq tm andalso
             wordsSyntax.is_word_literal (boolSyntax.lhs tm) andalso
             wordsSyntax.is_word_literal (boolSyntax.rhs tm) then
          SOME (wordsLib.WORD_EVAL_CONV tm)
        else NONE
      fun sample numeral =
        let
          val source = boolSyntax.rhs (Thm.concl
            (Library.checked_definition_rewrite_conv
               (List.map (fn v => assign (numeral v) v) variables) target))
        in case SmtReplayCanon.rewrite_shared
          {whole=Lib.K NONE,node=node} source of
             NONE => false
           | SOME theorem =>
               (Library.check_oracle_tags "SmtWordProve" "ring instance"
                 theorem;
                null (Thm.hyp theorem) andalso
                boolSyntax.Feq (boolSyntax.rhs (Thm.concl theorem)))
        end
        handle Feedback.HOL_ERR _ => false | Conv.UNCHANGED => false
      fun all_ones width = Arbnum.-
        (Arbnum.pow (Arbnum.two,width),Arbnum.one)
    in
      sample (Lib.K (Lib.K Arbnum.zero)) orelse
      sample (Lib.K (Lib.K Arbnum.one)) orelse
      List.exists (fn v => sample (fn x => Lib.K
        (if Term.aconv v x then Arbnum.one else Arbnum.zero)))
          independent orelse
      sample (Lib.K all_ones)
    end
    handle Feedback.HOL_ERR _ => false | Conv.UNCHANGED => false

  (* Try the outer ring identity over shared operands. Expose successive
     frontiers only if needed. A shared descendant stays opaque as long
     as any named ancestor still depends on it. *)
  fun ring_prove target =
    let
      val (left,right) = boolSyntax.dest_eq target
      val _ = Lib.can fcpLib.index_to_num (wordsSyntax.dim_of left) andalso
        (ring_operation left orelse ring_operation right) orelse
        raise ERR "ring_prove" "not a fixed-width word ring equation"
      fun operands tm = #2 (boolSyntax.strip_comb tm)
      val seen = SmtReplayCanon.new_pointer_table ()
      val shared = SmtReplayCanon.new_pointer_table ()
      val order = ref []
      fun record tm =
        if ring_operation tm then
          if SmtPointerTable.mark seen tm then
            (List.app record (operands tm); order := tm :: !order)
          else ignore (SmtPointerTable.mark shared tm)
        else ()
      val _ = (record left; record right)
      fun repeated tm = Option.isSome (SmtPointerTable.lookup shared tm)
      val depths = SmtReplayCanon.new_pointer_table ()
      fun depth tm = Option.getOpt (SmtPointerTable.lookup depths tm,0)
      val max_depth = ref 0
      fun propagate tm =
        let
          val deeper = depth tm + (if repeated tm then 1 else 0)
          fun update child =
            if ring_operation child andalso depth child < deeper then
              SmtPointerTable.insert depths child deeper else ()
        in
          max_depth := Int.max (!max_depth,deeper);
          List.app update (operands tm)
        end
      val original_variables = Susp.delay
        (fn () => SmtReplayImport.free_variables_dag target)
      val source_work = Susp.delay (fn () =>
        let
          val maximum = SmtResource.max_bv_replay_term_nodes
          val edges = ref 0
          fun count tm = if Term.is_comb tm then edges := !edges + 2 else ()
          val nodes = SmtResource.dag_nodes_up_to_with_inspector
            count maximum target
        in Int.min (maximum,nodes + !edges) end)
      (* Count the monomials and their total factor lengths in the
         distributed form. A product concatenates the factors of each
         pair, and a single monomial never needs distribution. *)
      fun affordable work schematic =
        let
          val seen = SmtReplayCanon.new_pointer_table ()
          fun plus (a,b) = Int.min (work+1,a+b)
          fun times (a,b) = if a > work div b then work+1 else a*b
          fun cost tm = SmtPointerTable.memo seen tm (fn () =>
            if ring_operation tm then
              case operands tm of
                [left,right] =>
                  let val (lm,lw) = cost left
                      val (rm,rw) = cost right
                  in if wordsSyntax.is_word_mul tm then
                       (times (lm,rm),plus (times (lm,rw),times (rm,lw)))
                     else (plus (lm,rm),plus (lw,rw)) end
              | [operand] => cost operand
              | _ => (1,work+1)
            else (1,1))
          val (left,right) = boolSyntax.dest_eq schematic
          val (lm,lw) = cost left
          val (rm,rw) = cost right
        in plus (plus (lm,rm),plus (lw,rw)) <= work end
      (* Substituting pure variable products for a common formal monomial
         multiplies every residual monomial by the same factor. No new ring
         cancellation is exposed. Word replay can still use finite-width
         properties of those products. *)
      fun common_factor atoms parameters residue =
        let
          val seen_products = SmtReplayCanon.new_pointer_table ()
          fun pure tm = SmtPointerTable.memo seen_products tm (fn () =>
            Term.is_var tm orelse wordsSyntax.is_word_mul tm andalso
              List.all pure (operands tm))
          datatype factors = Zero | Mixed
            | Uniform of (Term.term, Arbnum.num) Redblackmap.dict
          val empty = Redblackmap.mkDict Term.compare
          fun add_power (variable,power,table) =
            Redblackmap.insert (table,variable,Arbnum.+ (power,
              Option.getOpt (Redblackmap.peek (table,variable),Arbnum.zero)))
          fun same_power ((variable,power),(other,count)) =
            Term.aconv variable other andalso
            Arbnum.compare (power,count) = EQUAL
          fun sum (Zero,factors) = factors
            | sum (factors,Zero) = factors
            | sum (Uniform left,Uniform right) =
                if ListPair.allEq same_power
                     (Redblackmap.listItems left,Redblackmap.listItems right)
                then Uniform left else Mixed
            | sum _ = Mixed
          fun product (Zero,_) = Zero
            | product (_,Zero) = Zero
            | product (Uniform left,Uniform right) = Uniform
                (Redblackmap.foldl add_power left right)
            | product _ = Mixed
          val seen = SmtReplayCanon.new_pointer_table ()
          fun fields tm = SmtPointerTable.memo seen tm (fn () =>
            if Term.is_var tm andalso HOLset.member (parameters,tm) then
              Uniform (Redblackmap.insert (empty,tm,Arbnum.one))
            else if ring_operation tm then
              case operands tm of
                [left,right] =>
                  (if wordsSyntax.is_word_mul tm then product else sum)
                    (fields left,fields right)
              | [operand] => fields operand
              | _ => Mixed
            else if wordsSyntax.is_word_literal tm andalso
                    Arbnum.compare
                      (wordsSyntax.dest_word_literal tm,Arbnum.zero) = EQUAL
            then Zero
            else if Option.isSome (HOLset.find
                (fn variable => HOLset.member (parameters,variable))
                (SmtReplayImport.free_variables_dag tm)) then Mixed
            else Uniform empty)
        in
          List.all pure atoms andalso boolSyntax.is_eq residue andalso
          (case sum (fields (boolSyntax.lhs residue),
                     fields (boolSyntax.rhs residue)) of
             Uniform powers => Redblackmap.numItems powers > 0
           | _ => false)
        end
      exception DeclineFrontier
      exception ExpensiveView
      fun prove_view atoms goal =
        let
          fun prove schematic =
            let
              val _ = affordable (Susp.force source_work) schematic orelse
                raise ExpensiveView
              val _ = if SmtResource.current_budget () = SmtResource.Unbudgeted
                andalso not (Option.isSome (SmtReplayImport.bounded_raw_size
                  SmtResource.max_bv_replay_term_nodes schematic)) then
                  raise ExpensiveView
                else ()
              val result = Conv.QCONV wordsLib.WORD_ARITH_CONV schematic
              val residue = boolSyntax.rhs (Thm.concl result)
            in
              if boolSyntax.Teq residue then Drule.EQT_ELIM result
              else
                let val parameters = HOLset.difference
                  (SmtReplayImport.free_variables_dag residue,
                   Susp.force original_variables)
                in
                  if HOLset.isEmpty parameters orelse
                     common_factor atoms parameters residue then
                    raise DeclineFrontier
                  else raise ERR "ring_prove"
                    "word ring residual is unresolved"
                end
            end
        in prove_abstractly prove atoms goal end
      fun attempt exposed factored =
        let
          val visited = SmtReplayCanon.new_pointer_table ()
          val atoms = ref []
          fun opaque tm =
            if Term.is_var tm orelse wordsSyntax.is_word_literal tm then ()
            else atoms := tm :: !atoms
          fun collect tm =
            if SmtPointerTable.mark visited tm then
              if ring_operation tm then
                if repeated tm andalso
                     (exposed = 0 orelse depth tm >= exposed) then
                  atoms := tm :: !atoms
                else if factored andalso wordsSyntax.is_word_mul tm then
                  List.app opaque (operands tm)
                else List.app collect (operands tm)
              else opaque tm
            else ()
          val _ = (collect left; collect right)
        in prove_view (!atoms) target end
      (* Canonicalize commutation before comparing shared factors. A
         checked compact equation can then keep equal factors opaque even
         when their source allocations or product association differ. *)
      fun common_factors () =
        let
          val order = SmtReplayTermBridge.new_term_order_with_binder_order
            Term.compare ()
          val add_comm = Conv.REWR_CONV wordsTheory.WORD_ADD_COMM
          val mul_comm = Conv.REWR_CONV wordsTheory.WORD_MULT_COMM
          fun node tm =
            if wordsSyntax.is_word_add tm orelse wordsSyntax.is_word_mul tm
            then case operands tm of
                [left,right] =>
                  if order (left,right) = GREATER then
                    SOME ((if wordsSyntax.is_word_add tm then add_comm
                           else mul_comm) tm)
                  else NONE
              | _ => NONE
            else NONE
          val commute = SmtReplayCanon.new_shared_rewriter
            SmtSkeletonProve.anchor_left
            {whole=fn tm => if ring_operation tm then NONE else SOME NONE,
             node=node}
          val orientation = Conv.BINOP_CONV (fn tm =>
            case commute tm of NONE => Thm.REFL tm | SOME theorem => theorem)
            target
          val goal = boolSyntax.rhs (Thm.concl orientation)
          val (left,right) = boolSyntax.dest_eq goal
          fun abstract () =
            let
              val index = SmtResource.new_bounded_term_index_with_types
                {admit_binder=fn _ => false, intern_type=NONE} Array.maxLen
              val visited = SmtReplayCanon.new_pointer_table ()
              val seen = ref (Redblackset.empty Int.compare)
              val shared = ref (Redblackset.empty Int.compare)
              fun record tm =
                if ring_operation tm then
                  (case index tm of NONE => ()
                   | SOME id =>
                       if Redblackset.member (!seen,id) then
                         shared := Redblackset.add (!shared,id)
                       else seen := Redblackset.add (!seen,id);
                   if SmtPointerTable.mark visited tm then
                     List.app record (operands tm) else ())
                else ()
              val _ = (record left; record right)
              val retained = SmtReplayCanon.new_pointer_table ()
              val names = ref (Redblackset.empty Int.compare)
              val atoms = ref []
              fun select tm =
                if SmtPointerTable.mark retained tm then
                  if ring_operation tm then
                    (case index tm of
                       SOME id =>
                         if Redblackset.member (!shared,id) then
                           if Redblackset.member (!names,id) then ()
                           else (names := Redblackset.add (!names,id);
                                 atoms := tm :: !atoms)
                         else List.app select (operands tm)
                     | NONE => List.app select (operands tm))
                  else if Term.is_var tm orelse wordsSyntax.is_word_literal tm
                    then () else atoms := tm :: !atoms
                else ()
              val _ = (select left; select right)
            in prove_view (!atoms) goal end
          val theorem = SmtReplayTermBridge.nodewise_equality left right
            handle Feedback.HOL_ERR _ => abstract ()
        in Thm.EQ_MP (Thm.SYM orientation) theorem end
      fun deeper level error =
        if level > !max_depth orelse SmtResource.is_limit error then
          raise Feedback.HOL_ERR error
        else attempt level false
          handle Feedback.HOL_ERR next => deeper (level+1) next
      fun first () = attempt 0 false handle ExpensiveView =>
        (* After a concrete check, retain factors as names so the outer
           identity can still cancel them without distribution. *)
        if refutes_ring target then raise DeclineFrontier
        else
          let fun factored () = attempt 0 true
                handle Feedback.HOL_ERR _ => raise DeclineFrontier
          in common_factors ()
             handle DeclineFrontier => factored ()
                  | ExpensiveView => factored ()
                  | Feedback.HOL_ERR _ => factored ()
          end
    in
      (first () handle Feedback.HOL_ERR error =>
         if SmtResource.is_limit error orelse SmtPointerTable.size shared = 0
            orelse refutes_ring target then raise Feedback.HOL_ERR error
         else (List.app propagate (!order); deeper 1 error))
      handle DeclineFrontier =>
        raise ERR "ring_prove" "the shared ring frontier declined"
           | ExpensiveView =>
        raise ERR "ring_prove" "the distributed ring view is too large"
    end

  val divider_context :
    (SmtWordDivider.cache * SmtWordGraph.context) option ThreadLocal.t =
    ThreadLocal.new ()

  fun with_divider_context cache words proof target =
    let
      fun enter () =
        let val previous = Option.join (ThreadLocal.get divider_context)
        in ThreadLocal.set (divider_context, SOME (cache, words)); previous end
      fun leave previous = ThreadLocal.set (divider_context, previous)
    in Portable.bracket enter leave (fn _ => proof target) end

  fun divider_prove target =
    let
      val (cache,words) = case Option.join (ThreadLocal.get divider_context) of
          NONE => (SmtWordDivider.new_cache (),SmtWordGraph.new_context ())
        | SOME context => context
      val (elimination,theorem) =
        SmtWordDivider.prove_division cache words false target
    in SmtWordDivider.discharge (#dividers elimination) theorem end

  fun with_rewrite rewrite target fallback =
    if rewrite then SmtResource.or_else
      (fn () => SmtWordRewrite.prove target) fallback
    else fallback ()

  (* This route takes an already admitted goal. Its failure returns to
     the caller without restarting the shared naming pass. *)
  fun prove_native rewrite target =
    let
      val blast = SmtNonlinearAbstract.prove bv_th_lemma_prove_raw
      fun bitblast target = SmtResource.or_else
        (fn () => blast target)
        (fn () => normalized_blast blast target)
    in
      with_rewrite rewrite target
        (fn () => SmtResource.or_else
          (fn () => bv_resource_prove_after_admission
            "bv-th-lemma" bv_concat_schema_prove target)
          (fn () => SmtResource.or_else
            (fn () => bv_resource_prove_after_admission
              "bv-th-lemma" bitblast target)
            (fn () => divider_prove target)))
    end

  val smt_bv2nat_tm = Term.prim_mk_const {Thy="HolSmt", Name="smt_bv2nat"}
  fun is_native_unsigned tm =
    Term.is_comb tm andalso Term.same_const (Term.rator tm) smt_bv2nat_tm
  fun dest_unsigned_int tm =
    if is_native_unsigned tm then Term.rand tm
    else wordsSyntax.dest_w2n (intSyntax.dest_injected tm)
  fun is_unsigned_int tm =
    is_native_unsigned tm orelse
    (intSyntax.is_injected tm andalso wordsSyntax.is_w2n (Term.rand tm))

  val unroll_bit_sum = Susp.delay (fn () =>
    computeLib.CBV_CONV (computeLib.add_thms
      [cpcCoreTheory.word_bit_sum_compute]
      (computeLib.copy reduceLib.num_compset)))

  fun unsigned_bit_sum_conv tm =
    let
      val transfer =
        if is_native_unsigned tm then
          Conv.REWR_CONV HolSmtTheory.smt_bv2nat_def tm
        else Thm.REFL tm
      val expansion = Conv.CONV_RULE
        (Conv.RHS_CONV (Conv.REWR_CONV cpcCoreTheory.ubv_to_int_bits)) transfer
      fun unroll sum = Conv.THENC
        (Conv.RATOR_CONV (Conv.LAND_CONV wordsLib.SIZES_CONV),
         Susp.force unroll_bit_sum) sum
    in Conv.CONV_RULE (Conv.RHS_CONV unroll) expansion end

  val sum_rules =
    let
      open simpLib
      infix 8 ++
    in SmtSharedSimp.rules (boolSimps.bool_ss ++ wordsLib.SIZES_ss ++
      numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss ++
      rewrites [Conv.GSYM cpcCoreTheory.word_bit_extract_one]) end

  (* Different circuits can compute the same Boolean guard of an integer
     summand. Compare guards within each pair of integer endpoints before
     giving the resulting shared summands to linear arithmetic. *)
  fun align_conditional_summands tm =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      val representatives = ref (Redblackmap.mkDict
        (Lib.pair_compare (Arbint.compare, Arbint.compare)))
      fun guard_equality guard other =
        Lib.total bv_th_lemma_prove_raw (boolSyntax.mk_eq (guard, other))
      fun aligned term =
        let
          val (guard, yes, no) = boolSyntax.dest_cond term
          val key = (intSyntax.int_of_term yes, intSyntax.int_of_term no)
          val known = Option.getOpt
            (Redblackmap.peek (!representatives, key), [])
        in
          if List.exists (fn other => order (guard, other) = EQUAL) known then NONE
          else case Lib.get_first (guard_equality guard) known of
            SOME theorem => SOME (Thm.MK_COMB
              (Thm.MK_COMB (Thm.AP_TERM
                (#1 (boolSyntax.strip_comb term)) theorem, Thm.REFL yes),
               Thm.REFL no))
          | NONE =>
              (representatives := Redblackmap.insert
                 (!representatives, key, guard :: known); NONE)
        end
      fun node term =
        if Term.type_of term <> intSyntax.int_ty orelse
           not (boolSyntax.is_cond term) then NONE
        else
          let val (guard, yes, no) = boolSyntax.dest_cond term in
            if not (intSyntax.is_int_literal yes andalso
                    intSyntax.is_int_literal no) then NONE
            else if Arbint.< (intSyntax.int_of_term yes,
                              intSyntax.int_of_term no) then
              let
                val swap = if boolSyntax.is_neg guard then
                    HolSmtTheory.COND_NEG
                  else Conv.GSYM HolSmtTheory.COND_NEG
                val swapped = Conv.REWR_CONV swap term
                val rhs = boolSyntax.rhs (Thm.concl swapped)
              in
                SOME (case aligned rhs of
                    SOME same => Thm.TRANS swapped same
                  | NONE => swapped)
              end
            else aligned term
          end
    in SmtReplayCanon.rewrite_shared {whole = Lib.K NONE, node = node} tm end

  fun normalize_word_multiplication tm =
    let
      fun node term =
        if wordsSyntax.is_word_mul term then
          (SOME (Library.replay_minus_one_mul_conv term)
           handle Conv.UNCHANGED => NONE
                | Feedback.HOL_ERR error =>
                    if SmtResource.is_limit error then
                      raise Feedback.HOL_ERR error
                    else NONE)
        else NONE
    in
      case SmtReplayCanon.rewrite_shared {whole = Lib.K NONE, node = node} tm of
        SOME theorem => theorem
      | NONE => Thm.REFL tm
    end

  fun prove_bit_sums_raw target =
    let
      val expand = Conv.THENC
        (Conv.RAND_CONV normalize_word_multiplication, unsigned_bit_sum_conv)
      fun wholly tm =
        if is_unsigned_int tm then SOME (SOME (expand tm)) else NONE
      fun proof goal =
        let
          fun solve term =
            let
              val atoms = Library.arith_conditional_atoms term
              fun cannot _ = raise ERR "prove_bit_sums" "nonlinear bit sums"
            in SmtResource.or_else
              (fn () => Library.prove_abstracting_atoms_with
                {native_fallback = false} intLib.ARITH_PROVE atoms term)
              (fn () =>
                Library.arith_prove_conditional_bounds cannot atoms term)
            end
        in
          case align_conditional_summands goal of
            SOME theorem => Thm.EQ_MP (Thm.SYM theorem)
              (solve (boolSyntax.rhs (Thm.concl theorem)))
          | NONE => solve goal
        end
    in
      case SmtReplayCanon.rewrite_shared {whole = wholly, node = Lib.K NONE}
                                         target of
        NONE => raise ERR "prove_bit_sums" "no unsigned word conversion"
      | SOME theorem =>
          let
            val goal = boolSyntax.rhs (Thm.concl theorem)
            val normalized = Option.getOpt
              (SmtSharedSimp.normal_form sum_rules [] goal, Thm.REFL goal)
          in Thm.EQ_MP (Thm.SYM (Thm.TRANS theorem normalized))
            (proof (boolSyntax.rhs (Thm.concl normalized))) end
    end

  val smt_int2bv_tm = Term.prim_mk_const {Thy="HolSmt", Name="smt_int2bv"}

  (* Keep heavily shared operands schematic while proving an unsigned
     sum or range obligation. On a miss, the same method sees the original
     word operations. *)
  fun prove_with_shared_unsigned label prove target =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val operands = ref (HOLset.empty (SmtSkeletonProve.new_semantic_order ()))
      fun children term =
        if Term.is_comb term then [Term.rator term, Term.rand term] else []
      fun remember word =
        if Term.is_comb word andalso SmtPointerTable.mark seen word andalso
           SmtPointerTable.shared_enough 8 children
             {hint = SmtResource.pointer_code, same = Portable.pointer_eq}
             [word] then
          operands := HOLset.add (!operands, word)
        else ()
      val _ = SmtResource.app_dag
        (fn term => if is_unsigned_int term then
            remember (dest_unsigned_int term)
          else ()) target
    in
      case HOLset.listItems (!operands) of
        [] => prove target
      | words =>
          let
            fun schematic goal = SmtReplayTermBridge.align_conclusion goal
              (prove_abstractly prove words goal)
            val trial = SmtResource.limited_rung SmtResource.max_split_query_time
              (profile label schematic) target
            fun ordinary _ = SOME (prove target)
          in
            SmtResource.budget_ladder trial [ordinary]
          end
    end

  val prove_bit_sums =
    prove_with_shared_unsigned "word-bit-sums(shared-operands)" prove_bit_sums_raw

  fun is_int_word_conversion tm =
    is_unsigned_int tm orelse integer_wordSyntax.is_i2w tm orelse
    (Term.is_comb tm andalso Term.same_const (Term.rator tm) smt_int2bv_tm)

  val conversion_rewrite_rules = SmtSharedSimp.rules (simpLib.++
    (boolSimps.bool_ss, simpLib.rewrites [wordsTheory.w2w_id]))

  (* Congruence across a conversion preserves its operands' word and
     arithmetic equations. Reconcile those equations before lowering either
     conversion to its numeric or Boolean circuit. *)
  fun prove_conversion_rewrite target =
    let
      val _ = SmtResource.exists_dag is_int_word_conversion target orelse
        raise ERR "prove_conversion_rewrite" "no word and integer conversion"
      fun right theorem = boolSyntax.rhs (Thm.concl theorem)
      fun direct () =
        let
          val words = normalize_word_multiplication target
          val simplified = Option.getOpt
            (SmtSharedSimp.normal_form conversion_rewrite_rules []
               (right words),
             Thm.REFL (right words))
          val arithmetic = Conv.QCONV SmtReplayCanon.polynomial_components_conv
            (right simplified)
          val conversion = Thm.TRANS words (Thm.TRANS simplified arithmetic)
        in Thm.EQ_MP (Thm.SYM conversion)
             (SmtSkeletonProve.propositional_prove (right conversion)) end
      fun ordered target =
        let
          fun eligible term = Term.is_comb term andalso
            Term.same_const (Term.rator term) smt_int2bv_tm andalso
            SmtResource.exists_dag boolSyntax.is_cond (Term.rand term)
          val _ = SmtResource.exists_dag eligible target orelse
            raise ERR "prove_conversion_rewrite" "no conditional cast"
          fun normalize term =
            if eligible term then SOME
              (Conv.RAND_CONV SmtArithProve.ordered_conditional_conv term)
            else NONE
          val conversion = case SmtReplayCanon.rewrite_shared
            {whole = Lib.K NONE, node = normalize} target of
              SOME theorem => theorem
            | NONE => raise ERR "prove_conversion_rewrite"
                "conditional casts did not normalize"
          val (left, right) = boolSyntax.dest_eq (right conversion)
        in SmtReplayTermBridge.match_eq_mp (Thm.SYM conversion)
             (SmtReplayTermBridge.nodewise_equality left right) end
    in
      SmtResource.or_else direct (fn () =>
        case SmtResource.limited_rung SmtResource.max_split_query_time
          (profile "word-conversion(ordered-cast-congruence)" ordered)
          target SmtResource.Budgeted of
            SOME theorem => theorem
          | NONE => raise ERR "prove_conversion_rewrite"
              "conditional cast congruence exceeded its trial")
    end

  val numeric_word_rules =
    let
      open wordsTheory integerTheory cpcCoreTheory HolSmtTheory
      val word_rewrites =
        [smt_bv2nat_def, smt_int2bv_def, unsigned_value_equality,
         unsigned_value_less, integer_wordTheory.WORD_LTi,
         signed_value_from_unsigned,
         cpcRewriteTheory.uf_int2bv_bvult_equiv,
         cpcRewriteTheory.uf_int2bv_bvule_equiv,
         integer_wordTheory.w2n_i2w, integer_wordTheory.i2w_w2n,
         unsigned_value_conditional, unsigned_value_negate,
         unsigned_value_udiv, unsigned_value_umod,
         unsigned_value_bits, cpcRewriteTheory.concat_as_word,
         word_add_def, word_sub_def, word_mul_def, w2n_n2w, w2w_def,
         w2n_lsr, word_extract_def, combinTheory.o_THM, bitTheory.BITS_THM,
         smt_bvsdiv_smtlib, WORD_MSB_INT_MIN_LS, word_L_def, INT_MIN_def,
         UINT_MAX_def,
         w2w_id, Conv.GSYM INT_ADD, Conv.GSYM INT_MUL,
         INT_NUM_EDIV, INT_NUM_EMOD,
         INT_MOD_EMOD, smt_emod_total_eq_emod, smt_ediv_total_eq_ediv,
         emod_of_smaller_modulus,
         INT_GE, INT_GT, INT_NOT_LE, ZERO_LT_dimword, w2n_lt]
      open simpLib
      infix 8 ++
    in SmtSharedSimp.rules (boolSimps.bool_ss ++ wordsLib.SIZES_ss ++
         numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss ++
         rewrites word_rewrites)
    end

  (* Arithmetic word laws do not relate applications of an unknown
     predicate. Leave a conclusion that needs such a relation to the
     ordinary combined methods. Predicates inside numeric terms do not
     prevent applying word laws to those terms. *)
  fun has_opaque_predicate target =
    let
      exception Opaque
      fun inspect term =
        case boolSyntax.strip_comb term of
          (head, _ :: _) => if Term.is_var head then raise Opaque else ()
        | _ => ()
      fun children _ term =
        if SmtReplayCanon.proposition term orelse boolSyntax.is_cond term then
          List.filter (fn child => Term.type_of child = Type.bool)
            (#2 (boolSyntax.strip_comb term))
        else []
      val (_, conclusion) = boolSyntax.strip_imp_only target
    in
      (ignore (SmtResource.walk_dag children inspect (Lib.K true) conclusion);
       false) handle Opaque => true
    end

  fun integer_word_prove target =
    let
      val _ = not (has_opaque_predicate target) orelse
        raise ERR "integer_word_prove" "conclusion has an opaque predicate"
      fun right theorem = boolSyntax.rhs (Thm.concl theorem)
      fun simplify tm = Option.getOpt
        (SmtSharedSimp.normal_form numeric_word_rules [] tm, Thm.REFL tm)
      val first = simplify target
      fun prove residual =
        let
          val polynomial = Conv.QCONV
            SmtReplayCanon.polynomial_components_conv residual
          val normalized = Thm.TRANS polynomial (simplify (right polynomial))
          val body = right normalized
          fun with_ranges () =
            let
              val order = SmtSkeletonProve.new_semantic_order ()
              val bounds = ref (HOLset.empty order)
              val free = SmtReplayImport.free_variables_dag body
              fun collect tm =
                if is_unsigned_int tm andalso
                   HOLset.isSubset (SmtReplayImport.free_variables_dag tm, free)
                then bounds := HOLset.add (!bounds, dest_unsigned_int tm)
                else ()
              val _ = SmtResource.app_dag collect body
              fun fact word = Conv.CONV_RULE simplify
                (Drule.ISPEC word cpcCoreTheory.unsigned_value_range)
              val facts = List.map fact (HOLset.listItems (!bounds))
              val implication = boolSyntax.list_mk_imp
                (List.map Thm.concl facts, body)
              val theorem = SmtResource.or_else
                (fn () => SmtArithProve.prove implication)
                (fn () => SmtArithProve.conditional_prove implication)
            in Drule.LIST_MP facts theorem end
        in
          SmtReplayTermBridge.match_eq_mp (Thm.SYM normalized)
            (if Term.aconv body boolSyntax.T then boolTheory.TRUTH
             else with_ranges ())
        end
    in
      SmtReplayTermBridge.match_eq_mp (Thm.SYM first)
        (prove_with_shared_unsigned "integer-word(shared-operands)" prove
           (right first))
    end

  (* Pair universal variables by position and keep the open bodies' free
     variables distinct from the generated binders on either side. An
     unsigned word value supplies an integer witness in the required range.
     Conversely an integer in that range is recovered from its word image. *)
  fun prove_ranged_word_foralls fresh left right =
    let
      fun open_foralls term =
        if boolSyntax.is_forall term then
          let
            val (bound, body) =
              SmtSkeletonProve.admitted_dest_abs (Term.rand term)
            val variable = fresh (Term.type_of bound)
            val (rest, opened) = open_foralls
              (Term.subst [{redex = bound, residue = variable}] body)
          in (variable :: rest, opened) end
        else ([], term)
      val (words, left_body) = open_foralls left
      val (integers, guarded) = open_foralls right
      val (guard, right_body) = boolSyntax.dest_imp_only guarded
      val _ = not (null words) andalso length words = length integers andalso
              List.all (wordsSyntax.is_word_type o Term.type_of) words andalso
              List.all (fn term => Term.type_of term = intSyntax.int_ty) integers
        orelse raise ERR "prove_ranged_word_foralls" "different binder domains"
      val values = List.map (intSyntax.mk_injected o wordsSyntax.mk_w2n) words
      val ranges = List.map
        (fn word => Drule.ISPEC word cpcCoreTheory.unsigned_value_range) words
      val instances = ListPair.mapEq (fn (variable, value) =>
        {redex = variable, residue = value}) (integers, values)
      val equation = integer_word_prove (boolSyntax.mk_eq
        (left_body, Term.subst instances right_body))
      val guarded_values = Drule.SPECL values (Thm.ASSUME right)
      val (substituted_guard, _) =
        boolSyntax.dest_imp_only (Thm.concl guarded_values)
      val guard_values = Drule.LIST_MP ranges (integer_word_prove
        (boolSyntax.list_mk_imp (List.map Thm.concl ranges, substituted_guard)))
      val result = Thm.EQ_MP (Thm.SYM equation)
        (Thm.MP guarded_values guard_values)
      val reverse = Thm.DISCH right (Thm.GENL words result)
      val widths = List.map wordsSyntax.dim_of words
      val images = ListPair.mapEq integer_wordSyntax.mk_i2w (integers, widths)
      val transported = Drule.SPECL images (Thm.GENL words
        (Thm.EQ_MP equation (Drule.SPECL words (Thm.ASSUME left))))
      fun in_range (integer, width) =
        let
          val schema = Thm.INST_TYPE [{redex = Type.alpha, residue = width}]
            cpcCoreTheory.unsigned_value_i2w_in_range
          val inverse = Thm.SPEC integer schema
          val (range, _) = boolSyntax.dest_imp_only (Thm.concl inverse)
          val guard_proof = integer_word_prove (boolSyntax.mk_imp (guard, range))
        in Thm.MP inverse (Thm.MP guard_proof (Thm.ASSUME guard)) end
      val recovered = Rewrite.PURE_REWRITE_RULE
        (ListPair.mapEq in_range (integers, widths)) transported
      val forward = Thm.DISCH left
        (Thm.GENL integers (Thm.DISCH guard recovered))
    in Drule.IMP_ANTISYM_RULE forward reverse end

  fun binder_over domain term =
    if Term.is_comb term andalso
       Term.same_const (Term.rator term) boolSyntax.universal andalso
       Term.is_abs (Term.rand term) then
      let val (predicate, _) = Type.dom_rng (Term.type_of (Term.rator term))
      in domain (#1 (Type.dom_rng predicate)) end
    else false

  fun has_binder_over domain target =
    let
      exception Found
      fun inspect term = if binder_over domain term then raise Found else ()
    in
      (SmtResource.app_dag_with_pruning Term.is_abs inspect target; false)
      handle Found => true
    end

  fun binder_transport_nodes maximum target =
    SmtResource.walk_dag (fn _ => SmtSkeletonProve.term_children) ignore
      (fn nodes => nodes <= maximum) target

  fun prove_binder_transport target =
    let
      val word_binder = binder_over wordsSyntax.is_word_type
      val integer_binder = binder_over (fn ty => ty = intSyntax.int_ty)
      val fresh = SmtSkeletonProve.new_fresh_variable [target]
      val order = SmtSkeletonProve.new_semantic_order ()
      fun align (left, right) =
        if word_binder left andalso integer_binder right then
          prove_ranged_word_foralls fresh left right
        else if integer_binder left andalso word_binder right then
          Thm.SYM (prove_ranged_word_foralls fresh right left)
        else if order (left, right) = EQUAL then
          SmtSkeletonProve.nodewise_equality left right
        else
          let
            val (left_operator, left_operands) = boolSyntax.strip_comb left
            val (right_operator, right_operands) = boolSyntax.strip_comb right
          in
            if SmtReplayCanon.proposition left andalso
               Term.aconv left_operator right_operator andalso
               List.all (fn term => Term.type_of term = Type.bool) left_operands
            then ListPair.foldlEq (fn (a, b, same) =>
                   Thm.MK_COMB (same, align (a, b)))
                 (Thm.REFL left_operator) (left_operands, right_operands)
            else integer_word_prove (boolSyntax.mk_eq (left, right))
          end
    in align (boolSyntax.dest_eq target) end

  fun prove_with_rewrite rewrite target =
    let
      val quantified = boolSyntax.is_forall target
      val _ = if quantified then
        SmtResource.admit_quantified_word_tree "bv-th-lemma" target
        else ()
      val _ = require_bv_family "bv-th-lemma" target
    in
      let
        fun ordinary () =
          if quantified orelse native_word_tree target then
            prove_native rewrite target
          else SmtResource.or_else
            (fn () => SmtWordGraph.prove_with_retained target)
            (fn () => with_rewrite rewrite target
              (fn () =>
                 case name_word_circuit false target of
                   SOME (named, justify) =>
                     (require_native_tree "bv-th-lemma" named;
                      justify (prove_native true named))
                 | NONE => raise ERR "bv-th-lemma"
                     "no shared names reduce the unfolded term"))
        fun scalar () =
          if SmtResource.exists_dag is_int_word_conversion target then
            let
              fun bit_sums () = bv_dag_resource_prove_after_admission
                "word-bit-sums" prove_bit_sums target
              fun integer_words () = bv_dag_resource_prove_after_admission
                "integer-word" integer_word_prove target
              fun literal_endpoints tm =
                if Term.type_of tm <> intSyntax.int_ty orelse
                   not (boolSyntax.is_cond tm) then false
                else let val (_, yes, no) = boolSyntax.dest_cond tm in
                  intSyntax.is_int_literal yes andalso intSyntax.is_int_literal no
                end
              fun uses_bits tm = wordsSyntax.is_word_bit tm orelse
                wordsSyntax.is_word_extract tm orelse
                wordsSyntax.is_word_bits tm orelse wordsSyntax.is_word_slice tm orelse
                wordsSyntax.is_word_msb tm orelse wordsSyntax.is_word_lsb tm
            in
              if SmtResource.exists_dag literal_endpoints target then
                SmtResource.or_else bit_sums
                  (fn () => SmtResource.or_else integer_words ordinary)
              else SmtResource.or_else integer_words (fn () =>
                if SmtResource.exists_dag uses_bits target then
                  SmtResource.or_else bit_sums ordinary
                else ordinary ())
            end
          else ordinary ()
      in
        if boolSyntax.is_eq target andalso
           has_binder_over wordsSyntax.is_word_type target andalso
           has_binder_over (fn ty => ty = intSyntax.int_ty) target then
          SmtResource.or_else (fn () => bv_resource_prove_after_admission_using
            binder_transport_nodes "word-binder-transport"
            prove_binder_transport target) scalar
        else scalar ()
      end
    end

  val prove = prove_with_rewrite true
  val prove_after_rewrite = prove_with_rewrite false
end
