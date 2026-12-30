(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtStepProve :> SmtStepProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtStepProve"

  fun profile name f x =
    Profile.profile_with_exn_name ("step(" ^ name ^ ")") f x

  datatype theory =
      FloatingPoint
    | Strings
    | Sequences
    | Bags
    | ArraysSets
    | Datatypes
    | Words
    | Arithmetic

  val all_theories =
    [FloatingPoint, Strings, Sequences, Bags, ArraysSets, Datatypes, Words,
     Arithmetic]

  fun theory_name theory =
    case theory of
      FloatingPoint => "floating point"
    | Strings => "strings"
    | Sequences => "sequences"
    | Bags => "bags"
    | ArraysSets => "arrays/sets"
    | Datatypes => "datatypes"
    | Words => "words"
    | Arithmetic => "arithmetic"

  fun is_string_value_type ty =
    case Lib.total Type.dest_thy_type ty of
      SOME {Thy = "smtstring", ...} => true
    | _ => false

  (* An atom about strings or regular languages themselves, such as an
     equation between two strings, unlike a comparison of their lengths. *)
  fun is_string_atom t =
    Term.type_of t = Type.bool andalso Term.is_comb t andalso
    List.exists (is_string_value_type o Term.type_of)
      (#2 (boolSyntax.strip_comb t))

  (* The datatypes whose constructors the datatype prover reasons about.
     Lists belong to the sequence prover, and [one] has no facts to use. *)
  fun datatype_type ty =
    SmtDatatypeProve.datatype_owned_type ty andalso
    not (listSyntax.is_list_type ty) andalso ty <> oneSyntax.one_ty

  (* Whether the values of [ty] are among those the theory is about. *)
  fun carries theory ty =
    let
      fun operator segments =
        case Lib.total Type.dest_thy_type ty of
          SOME {Thy, ...} => Lib.mem Thy segments
        | NONE => false
    in
      case theory of
        FloatingPoint => operator ["binary_ieee", "smtfloat"]
      | Strings =>
          is_string_value_type ty orelse ty = stringSyntax.string_ty orelse
          ty = stringSyntax.char_ty
      | Sequences => listSyntax.is_list_type ty
      | Bags => Lib.can Type.dom_rng ty
      | ArraysSets => Lib.can Type.dom_rng ty
      | Datatypes => datatype_type ty
      | Words => wordsSyntax.is_word_type ty
      | Arithmetic => Library.is_number_type ty
    end

  (* A numeral that is an argument of a word operation or of an index into a
     word: such a number is no arithmetic. *)
  fun index_numeral tm =
    Term.is_comb tm andalso numSyntax.is_numeral (Term.rand tm) andalso
    let val head = #1 (boolSyntax.strip_comb tm) in
      Term.is_const head andalso
      Lib.mem (#Thy (Term.dest_thy_const head)) ["words", "fcp"]
    end

  val itself_case_tm =
    let val equation = Thm.concl (Drule.SPEC_ALL boolTheory.itself_case_thm)
    in #1 (boolSyntax.strip_comb (boolSyntax.lhs equation)) end

  fun numeric_conditional term =
    Term.same_const boolSyntax.conditional term andalso
    let
      val (_, branches) = Type.dom_rng (Term.type_of term)
      val (branch, _) = Type.dom_rng branches
    in Library.is_number_type branch end

  fun is_collection_image_type ty =
    case Lib.total Type.dest_thy_type ty of
      SOME {Thy = "smtstring", Tyop = "smtstr", ...} => true
    | SOME {Thy = "smtfloat", Tyop = "smtfp", ...} => true
    | SOME {Thy = "binary_ieee", Tyop = "float", ...} => true
    | _ => false

  (* Discover the theories and ordering hints in one walk over shared
     subterms. A word literal stays closed, and an index numeral is skipped. *)
  fun theories_of t =
    let
      val floating_point = ref false
      val strings = ref false
      val string_atoms = ref false
      val sequences = ref false
      val bags = ref false
      val lowered_bags = ref false
      val arrays = ref (SmtArrayProve.has_function_equality_disjunct t)
      val datatypes = ref false
      val words = ref false
      val arithmetic = ref false
      val finiteness = ref false
      val finite_image = ref false
      val set_echo = ref false
      val conditional = ref false
      val fp_term = SmtFpProve.new_is_fp_theory_term ()
      val bag_encoding = SmtBagProve.new_encoding_classifier ()
      fun note_bags subterm =
        if !lowered_bags then ()
        else case bag_encoding subterm of
          NONE => ()
        | SOME SmtBagProve.Direct => bags := true
        | SOME SmtBagProve.LoweredExtremum =>
            (lowered_bags := true; bags := true)
      fun test found predicate subterm =
        if !found orelse not (predicate subterm) then () else found := true
      fun note in_value subterm =
        let val ty = Term.type_of subterm in
          test floating_point fp_term subterm;
          test strings SmtStringProve.is_string_theory_node subterm;
          test string_atoms is_string_atom subterm;
          if in_value then ()
          else test sequences SmtSeqProve.is_sequence_head subterm;
          note_bags subterm;
          test arrays SmtArrayProve.is_array_family_node subterm;
          test set_echo SmtArrayProve.is_set_echo_node subterm;
          test conditional numeric_conditional subterm;
          if carries Words ty then words := true
          else if carries Arithmetic ty then arithmetic := true
          (* A type witness alone needs no datatype reasoning. Its case
             operator can have a result of any type. *)
          else if (carries Datatypes ty andalso
                   not (boolSyntax.is_the_value subterm)) orelse
                  Term.same_const itself_case_tm subterm then datatypes := true
          else ()
        end
      val seen = SmtReplayCanon.new_pointer_table ()
      (* String values are opened last: the lists inside them are not
         sequence terms, unless they also occur outside. *)
      val values = ref []
      fun note_image term finite =
        if finite andalso not (!finite_image) andalso Term.is_comb term
           andalso is_collection_image_type (Term.type_of term)
        then finite_image := true else ()
      (* A node enters the table when it is left (see [SmtResource.scan]).
         Its cached flag records finiteness below that shared node. *)
      fun walk in_value under subterm =
        case SmtPointerTable.probe seen subterm of
          SmtPointerTable.Bound finite => finite
        | SmtPointerTable.Unbound place =>
            let
              val _ = note in_value subterm
              val here = SmtReplayCanon.is_finiteness_head subterm
              val _ = if here then finiteness := true else ()
              val below =
                if wordsSyntax.is_word_literal subterm then false
                else if not in_value andalso
                        SmtSeqProve.is_smtstr_value subterm then
                  (values := subterm :: !values; false)
                else
                  walk_children in_value (under orelse Term.is_abs subterm)
                    (if index_numeral subterm then [Term.rator subterm]
                     else SmtResource.term_children_under under subterm)
              val finite = here orelse below
              val _ = note_image subterm below
              val _ = SmtPointerTable.settle seen place subterm finite
            in finite end
      and walk_children in_value under children =
        List.foldl (fn (child, finite) => walk in_value under child orelse finite)
          false children
      val _ = walk false false t
      val () = List.app (fn value => note_image value
        (walk_children true false (SmtResource.term_children value))) (!values)
    in
      (List.mapPartial (fn (theory, found) =>
           if !found then SOME theory else NONE)
         [(FloatingPoint, floating_point), (Strings, strings),
          (Sequences, sequences), (Bags, bags), (ArraysSets, arrays),
          (Datatypes, datatypes), (Words, words), (Arithmetic, arithmetic)],
       !string_atoms, !finiteness, !conditional, !lowered_bags, !finite_image,
       !set_echo)
    end

  fun mentions_arithmetic t =
    List.exists (fn theory => theory = Arithmetic) (#1 (theories_of t))

  fun conditional_arithmetic_rungs t =
    let val {ordinary, opaque, bounds, split} =
      SmtArithProve.step_conditional_rungs t
    in
      (profile "arithmetic" ordinary,
       [profile "arithmetic:opaque" opaque, profile "arithmetic:bounds" bounds,
        profile "arithmetic:cases" split])
    end

  fun uninterpreted ty =
    ty <> Type.bool andalso
    not (List.exists (fn theory => carries theory ty) all_theories)

  (* The theory that the head of an application belongs to: sequences for the
     heads their prover reads, otherwise that of the segment of a constant, or
     of its result for the constants of HolSmt.  A variable belongs to
     none. *)
  fun theory_of_application t =
    let
      val head = #1 (boolSyntax.strip_comb t)
      fun of_result () =
        List.find (fn theory => carries theory (Term.type_of t)) all_theories
    in
      if not (Term.is_const head) then NONE
      else if SmtSeqProve.is_sequence_head head then SOME Sequences
      else
        case #Thy (Term.dest_thy_const head) of
          "binary_ieee" => SOME FloatingPoint
        | "smtfloat" => SOME FloatingPoint
        | "smtstring" => SOME Strings
        | "smtstringz3" => SOME Strings
        | "string" => SOME Strings
        | "bag" => SOME Bags
        | "pred_set" => SOME ArraysSets
        | "combin" => SOME ArraysSets
        | "pair" => SOME Datatypes
        | "words" => SOME Words
        | "integer_word" => SOME Words
        | "bitstring" => SOME Words
        | "bit" => SOME Arithmetic
        | "int_bitwise" => SOME Arithmetic
        | "option" => SOME Datatypes
        | "sum" => SOME Datatypes
        | "smtfloatReplay" => SOME FloatingPoint
        | "fcp" => SOME Words
        | "num" => SOME Arithmetic
        | "prim_rec" => SOME Arithmetic
        | "arithmetic" => SOME Arithmetic
        | "numeral" => SOME Arithmetic
        | "integer" => SOME Arithmetic
        | "realax" => SOME Arithmetic
        | "real" => SOME Arithmetic
        | "intreal" => SOME Arithmetic
        | "HolSmt" => of_result ()
        (* membership is defined in [bool] *)
        | "bool" =>
            if pred_setSyntax.is_in t then SOME ArraysSets else NONE
        | _ =>
            if TypeBase.is_constructor head orelse TypeBase.is_case t then
              SOME Datatypes
            else NONE
    end

  (* How the provers of [theories] read the head of an application.  The
     arithmetic, word and array provers classify their own heads.  Other
     provers can still read their operators when congruence is supplied. *)
  fun reading theories t =
    case theory_of_application t of
      NONE => SmtArithProve.Unread
    | SOME theory =>
        if not (List.exists (fn other => other = theory) theories) then
          SmtArithProve.Unread
        else if theory = Arithmetic then SmtArithProve.reading t
        else
          let
            fun by decides =
              if decides t then SmtArithProve.Decides else SmtArithProve.Partly
          in
            case theory of
              Words => by SmtWordProve.decides
            | ArraysSets => by SmtArrayProve.decides
            | _ =>
                if TypeBase.is_constructor (#1 (boolSyntax.strip_comb t))
                then SmtArithProve.Decides else SmtArithProve.Partly
          end

  (* An application that the provers of [theories] may not relate to another
     one with the same head: no connective, and either they do not decide the
     equality of two of them from that of the arguments, or the theory of the
     head does not decide the equality of some argument, or of the value unless
     it is a truth value. *)
  fun takes_part theories t =
    let
      val (head, arguments) = boolSyntax.strip_comb t
      val theory = theory_of_application t
      val connective =
        not (Option.isSome theory) andalso Term.is_const head andalso
        Lib.mem (#Thy (Term.dest_thy_const head)) ["bool", "min"]
      fun undecided theory =
        List.exists (not o carries theory o Term.type_of) arguments orelse
        (Term.type_of t <> Type.bool andalso
         not (carries theory (Term.type_of t)))
    in
      not connective andalso
      (reading theories t <> SmtArithProve.Decides orelse
       undecided (valOf theory))
    end

  fun is_opaque_application t =
    Term.is_comb t andalso
    not (Option.isSome (theory_of_application t)) andalso takes_part [] t

  (* A variable stands for an application if no prover reads its head.  A
     constructor is always kept: it is distinct from the other constructors
     of its type. *)
  fun abstracted theories t =
    reading theories t = SmtArithProve.Unread andalso
    not (TypeBase.is_constructor (#1 (boolSyntax.strip_comb t)))

  (* A guarded arithmetic atom can use the same checked methods as the
     whole goal. The ordinary trial then cannot block the guarded proof. *)
  fun prove_arithmetic_atom t =
    if SmtResource.exists_dag numeric_conditional t then
      let val (ordinary, branches) = conditional_arithmetic_rungs t
      in SmtResource.budget_ladder ordinary branches end
    else SmtArithProve.prove t

  fun closed_type ty = uninterpreted ty orelse is_string_value_type ty

  (* [leaf] proves the arithmetic atoms of the skeleton. *)
  fun skeleton leaf t =
    #theorem (SmtSkeletonDispatch.prove
      (SmtSkeletonDispatch.new_context leaf) t)

  (* The methods of one theory for [t], as rungs of a budget ladder.  The
     string searches are not among them (see [prove_under]).  String
     evaluation is left out if not [evaluate]. *)
  fun theory_rungs word_prover cases evaluate t theory =
    let
      fun named name rung budget = profile name rung budget
      fun rung name prove =
        named name (SmtResource.budget_rung (fn () => prove t))
      val admission = SmtDatatypeProve.default_admission
    in
      case theory of
        FloatingPoint =>
          [rung "floating-point"
             (SmtFpProve.fp_prove_with_decompositions_and_arith
                SmtArithProve.prove [])]
      | Strings =>
          named "strings:rewrite" (SmtStringProve.string_step_rewrite_rung t)
          :: rung "strings:order" SmtSeqEquations.order_prove
          :: (if evaluate then
                [named "strings:evaluation"
                   (SmtStringProve.string_step_evaluation_rung
                      SmtArithProve.prove t)]
              else [])
      | Sequences =>
          [named "sequences"
             (fn budget => SmtSeqProve.seq_rung (admission ()) budget t)]
      | Bags =>
          [named "bags"
             (SmtBagProve.bag_rung prove_multiplicities t)]
      | ArraysSets => [named "arrays/sets" (SmtArrayProve.array_rung t)]
      | Datatypes =>
          [rung "datatypes"
             (SmtDatatypeProve.datatype_prove_without_metis_with_admission
                (admission ()))]
      | Words => [rung "words" word_prover]
      | Arithmetic =>
          if cases then
            let val (ordinary, branches) = conditional_arithmetic_rungs t
            in ordinary :: branches end
          else [rung "arithmetic" SmtArithProve.prove]
    end

  and ladder cases (close, close_propositional)
      early leaf evaluate lowered_bags theories t =
    let
      val (first, others) =
        if lowered_bags then
          List.partition (fn theory => theory = Bags) theories
        else ([], theories)
      val rungs = List.concat o List.map
        (theory_rungs SmtWordProve.prove_after_rewrite cases evaluate t)
      val word_rewrite =
        if List.exists (Lib.equal Words) theories then
          [profile "words:rewrite" (SmtResource.budget_rung
             (fn () => SmtWordRewrite.prove t))]
        else []
      fun lift rung budget = Option.map close (rung budget)
      val skeleton_rung = profile "skeleton"
        (SmtResource.budget_rung (fn () => skeleton leaf t))
    in
      (* Lowered bag guards can trigger integer case splits in the skeleton.
         Read their checked multiplicities first. *)
      SmtResource.budget_ladder
        (profile "propositional" (SmtResource.budget_rung (fn () =>
           close_propositional (SmtSkeletonProve.propositional_prove t))))
        (early @ List.map lift
          (rungs first @ word_rewrite @ skeleton_rung :: rungs others))
    end

  (* The theory methods on an atom. *)
  and theory_prove_with wanted atom =
    case List.concat (List.map
                        (theory_rungs SmtWordProve.prove false true atom)
                        (List.filter wanted (#1 (theories_of atom)))) of
      [] => raise ERR "theory_prove" "the atom belongs to no theory"
    | first :: rest => SmtResource.budget_ladder first rest

  (* [t] with its equations of uninterpreted types closed, by the
     propositional methods and the provers of its theories that [wanted]
     selects. *)
  and closed_prove leaf wanted t =
    let
      val (closed, reopen) =
        SmtCongruence.close_equalities closed_type t
      val (theories, _, _, _, lowered_bags, _, _) = theories_of closed
    in
      reopen (ladder false (Lib.I, Lib.I) [] leaf true lowered_bags
        (List.filter wanted theories) closed)
    end

  (* Theories are combined by congruence: each proves the equations of its
     own sort between the arguments of the applications that take part, and
     the equations of those applications follow. *)
  and combination_with leaf wanted theories =
    SmtCongruence.congruence
      {takes_part = takes_part theories,
       abstract = abstracted theories,
       values = SmtCongruence.distinct_literals closed_type,
       equation = fn ty =>
         closed_prove leaf (fn theory =>
           wanted theory andalso carries theory ty),
       goal = closed_prove leaf wanted,
       counterexample = SmtArithProve.ordered_counterexample}

  and prove_multiplicities t =
    SmtResource.or_else (fn () => SmtArithProve.prove t)
      (fn () =>
        let
          fun wanted theory = theory <> Bags andalso theory <> ArraysSets
          val theories = List.filter wanted (#1 (theories_of t))
          val combined = Susp.delay (fn () =>
            combination_with (theory_prove_with wanted) wanted theories t)
          fun other theory = wanted theory andalso theory <> Arithmetic
          fun rounds () = #rounds (Susp.force combined) ()
          fun split budget = #split (Susp.force combined) budget
        in
          SmtResource.budget_ladder
            (SmtResource.budget_rung (fn () =>
               closed_prove (theory_prove_with other) other t))
            [SmtResource.budget_rung rounds, split]
        end)

  fun theory_prove t = theory_prove_with (fn _ => true) t
  fun combination wanted = combination_with theory_prove wanted

  (* Separate the cheap checked rewrite from congruence, which can
     enumerate pairs of scalar applications. If some order constraints
     do not follow from the equalities, give the full theory a chance
     before searching the stronger obligation by congruence. *)
  fun ordered_scalar t =
    let
      val (premises, conclusion) = boolSyntax.strip_imp_only t
      val assumptions = List.map Thm.ASSUME premises
      val {equalities, remaining, preserves_orders} =
        SmtArithProve.order_equalities assumptions
      fun close facts theorem =
        let
          val result = List.foldl (fn (fact, th) =>
            SmtReplayTermBridge.match_mp th fact) theorem facts
        in List.foldr (fn (p, th) => Thm.DISCH p th) result premises end
      fun imply facts =
        boolSyntax.list_mk_imp (List.map Thm.concl facts, conclusion)
      fun congruence () =
        let val facts = equalities @ remaining in
          case SmtCongruence.equality_prove (imply facts) of
            SmtCongruence.EqualityProof theorem => close facts theorem
          | _ => raise ERR "order-congruence" "scalar equality declined"
        end
      fun rewrite () =
        let
          val order = SmtSkeletonProve.new_semantic_order ()
          fun orient (th, rules) =
            Redblackmap.insert
              (rules, boolSyntax.rhs (Thm.concl th), Thm.SYM th)
          val rules = List.foldl orient (Redblackmap.mkDict order) equalities
          fun whole node =
            if Term.is_abs node then SOME NONE
            else Option.map (SOME o SmtReplayTermBridge.exact_left node)
                   (Redblackmap.peek (rules, node))
          fun reflexive node =
            if boolSyntax.is_eq node then
              let val (a, b) = boolSyntax.dest_eq node in
                if order (a, b) = EQUAL then
                  SOME (Drule.EQT_INTRO
                    (SmtReplayTermBridge.nodewise_equality a b))
                else NONE
              end
            else NONE
        in
          case SmtReplayCanon.rewrite_shared {whole = whole, node = reflexive}
                                            (imply remaining) of
            NONE => raise ERR "order-rewrite" "unchanged scalar obligation"
          | SOME eq =>
              let
                val proof = SmtArrayProve.propositional_prove
                  (boolSyntax.rhs (Thm.concl eq))
              in close remaining
                (SmtReplayTermBridge.match_eq_mp (Thm.SYM eq) proof)
              end
        end
      val proof =
        if List.null equalities then NONE
        else SOME {preserves_orders = preserves_orders, rewrite = rewrite,
                   congruence = congruence}
    in {point = fn () => SmtArithProve.ordered_instance equalities t,
        proof = proof} end

  (* First-order search, which also instantiates quantified premises.  It
     reads a term as a tree, so shared subterms are named. *)
  fun first_order target =
    SmtResource.metis_rung (fn target =>
      let val (named, back) = SmtCongruence.name_shared target
      in back (metisLib.METIS_PROVE [] named) end) target

  (* The rungs of the theories in [theories] on each of [forms], a term with
     the way back from its theorem. *)
  fun deferred_rungs theories forms =
    List.concat (List.map (fn theory =>
        List.concat (List.map (fn (target, back) =>
            List.map (fn rung => fn budget => Option.map back (rung budget))
              (theory_rungs SmtWordProve.prove false true target theory))
          forms))
      theories)

  val logic_rules = SmtSharedSimp.rules (simpLib.++
    (boolSimps.bool_ss, simpLib.rewrites
      [HolSmtTheory.xor_def, listTheory.ALL_DISTINCT, listTheory.MEM]))
  val xor_tm = Term.prim_mk_const {Thy = "HolSmt", Name = "xor"}

  fun normalize_logic target =
    if SmtResource.exists_dag (fn term =>
         Term.same_const xor_tm term orelse
         Term.same_const listSyntax.all_distinct_tm term) target then
      case SmtSharedSimp.normal_form logic_rules [] target of
        SOME theorem => theorem
      | NONE => raise Conv.UNCHANGED
    else raise Conv.UNCHANGED

  (* After every method declined [target]: once more on its normal form,
     which has the closed subterms evaluated.  Then the final methods on the
     normal form: the string searches, the [deferred] theories, the
     combination of theories, its case splits and first-order search.  String
     evaluation reads a canonical form and evaluates closed subterms itself,
     so it is not repeated if evaluation is all that the two forms differ
     in.  The ladder raises the error of its last rung. *)
  fun after_normalisation (string_search, string_retry)
                          theories deferred lowered_bags target =
    let
      val evaluate =
        SmtFpGraph.ground_eval_with SmtStringProve.ground_eval_conv
      val (evaluation, normalisation) =
        profile "normalise" (fn () =>
          let
            val evaluation =
              Conv.QCONV (SmtStringProve.evaluate_closed_conv evaluate) target
            val canon = Conv.QCONV
              (Conv.THENC (normalize_logic,
                           SmtReplayCanon.cpc_canon_conv))
              (boolSyntax.rhs (Thm.concl evaluation))
          in (evaluation, Thm.TRANS evaluation canon) end) ()
      val normalised = boolSyntax.rhs (Thm.concl normalisation)
      val changed =
        not (SmtReplayCanon.equality_operands_alpha_equal
               (Thm.concl normalisation))
      fun back theorem = Thm.EQ_MP (Thm.SYM normalisation) theorem
      val strings = List.exists (fn theory => theory = Strings) theories
      fun evaluate () =
        not (strings andalso
             Term.aconv
               (SmtStringProve.canonical_form
                  (boolSyntax.rhs (Thm.concl evaluation)))
               (SmtStringProve.canonical_form normalised))
      fun final () =
        let
          val search =
            if strings then
              [fn _ => SOME (profile "strings:search" string_search
                                     (normalised, back))]
            else []
          val forms =
            (target, Lib.I) :: (if changed then [(normalised, back)] else [])
          val arrays = List.exists (fn theory => theory = ArraysSets) theories
          fun nonarray theory = theory <> ArraysSets
          fun guarded build =
            Exn.Res (build ())
            handle error as Feedback.HOL_ERR detail =>
              if SmtResource.is_limit detail then raise error
              else Exn.Exn error
          val original = Susp.delay (fn () =>
            guarded (fn () =>
              (combination (fn _ => true) (theories @ deferred) normalised,
               Lib.I)))
          (* An opaque application can depend on its entire function
             argument. Supply those congruence laws before projection. *)
          val opaque = is_opaque_application
          fun function_operand t =
            Term.is_comb t andalso
            Lib.can Type.dom_rng (Term.type_of (Term.rand t)) andalso opaque t
          fun has_function_operand t =
            SmtResource.exists_dag function_operand t
          val higher_order = arrays andalso has_function_operand normalised
          fun reduce with_congruence target =
            let
              val congruences =
                if with_congruence then
                  SmtCongruence.functional_instances opaque
                else (fn _ => [])
            in
              SOME (SmtArrayProve.reduce_with congruences target)
              handle Conv.UNCHANGED => NONE
            end
          val reduction = Susp.delay (fn () =>
            if arrays then reduce higher_order normalised else NONE)
          val methods = Susp.delay (fn () =>
            case Susp.force reduction of
              NONE => Susp.force original
            | SOME (target, undo) =>
                guarded (fn () =>
                  (combination nonarray
                     (List.filter nonarray (#1 (theories_of target))) target,
                   undo)))
          fun combine saved (_ : SmtResource.step_budget) =
            SOME (back (profile "combination" (fn () =>
              let val (method, undo) = Exn.release (Susp.force saved)
              in undo (#rounds method ()) end) ()))
          val reduced_counterexample = ref false
          fun unless_disproved prove budget =
            if !reduced_counterexample then
              raise ERR "array-reduction" "scalar observation counterexample"
            else prove budget
          fun disprove flag =
            (flag := true;
             raise ERR "array-reduction" "scalar observation counterexample")
          val ordered = Susp.delay (fn () =>
            Option.map (fn (target, undo) => (ordered_scalar target, undo))
              (Susp.force reduction))
          val counterexample_at_point = Susp.delay (fn () =>
            case Susp.force ordered of
              NONE => false
            | SOME ({point, ...}, _) =>
                (case point () of
                   NONE => false
                 | SOME instance =>
                     (case SmtCongruence.equality_prove instance of
                        SmtCongruence.EqualityCounterexample => true
                      | _ => false)))
          fun prove_reduced flag goal =
            case SmtCongruence.equality_prove goal of
              SmtCongruence.OtherTheories =>
                if Susp.force counterexample_at_point then disprove flag
                else SmtArrayProve.propositional_prove goal
            | SmtCongruence.EqualityProof theorem => theorem
            | SmtCongruence.EqualityCounterexample => disprove flag
          fun order_rung name select budget =
            SmtResource.budget_rung (fn () =>
              case Susp.force ordered of
                SOME ({proof = SOME plan, ...}, undo) =>
                  back (undo (profile name (select plan) ()))
              | _ => raise ERR name "no scalar order equalities")
              budget
          fun order_congruence preserves =
            order_rung "order-congruence"
              (fn {preserves_orders, congruence, ...} =>
                if preserves_orders = preserves then congruence
                else raise ERR "order-congruence" "different order premises")
          fun reduced budget =
            case Susp.force reduction of
              NONE => raise ERR "array-reduction" "no array observations"
            | SOME (target, undo) =>
                SmtResource.budget_rung (fn () =>
                  back (undo (profile "array-reduction"
                    (prove_reduced reduced_counterexample) target)))
                  budget
          fun reduced_theory budget =
            case Susp.force reduction of
              NONE => raise ERR "array-reduction" "no array observations"
            | SOME (target, undo) =>
                SmtResource.budget_rung (fn () =>
                  let
                    val (closed, reopen) =
                      SmtCongruence.close_equalities closed_type target
                    val theories =
                      List.filter nonarray (#1 (theories_of closed))
                    val rungs = List.concat
                      (List.map (theory_rungs SmtWordProve.prove false true closed)
                         theories)
                    val theorem = SmtResource.budget_ladder
                      (SmtResource.budget_rung (fn () =>
                        skeleton theory_prove closed)) rungs
                  in back (undo (reopen theorem)) end) budget
          val stores = arrays andalso SmtArrayProve.has_update_comb normalised
          fun theory_first () =
            stores orelse
            (case Susp.force ordered of
               SOME ({proof = SOME {preserves_orders, ...}, ...}, _) =>
                 not preserves_orders
             | _ => false)
          fun scalar_theory early budget =
            if theory_first () = early then reduced_theory budget
            else raise ERR "array-reduction" "scalar theory already placed"
          fun combined budget =
            if higher_order andalso not (Option.isSome (Susp.force reduction))
            then raise ERR "combination" "unchanged by array reduction"
            else combine methods budget
          fun split saved budget =
            Option.map back (profile "case-split" (fn () =>
              let val (method, undo) = Exn.release (Susp.force saved)
              in Option.map undo (#split method budget) end) ())
          val equations =
            if strings orelse List.exists (fn theory => theory = Sequences)
                                theories then
              let val rung = SmtSeqEquations.split_rung normalised in
                [fn budget => Option.map back
                  (profile "word-equations:split" rung budget)]
              end
            else []
          val retry = if strings then
                        [profile "strings:lemmas:retry" string_retry]
                      else []
          fun if_projected prove budget =
            case Susp.force reduction of
              SOME _ => prove budget
            | NONE => raise ERR "combination" "unchanged by array reduction"
          val last =
            (if arrays then
               [unless_disproved (scalar_theory false)]
             else []) @
            [unless_disproved (split methods)] @
            (if higher_order then [if_projected (split original)] else []) @
            equations @ retry @
            [fn budget => Option.map back
              (profile "metis" (first_order normalised) budget)]
          val array_rungs =
            if arrays then
              [order_rung "order-rewrite" #rewrite] @
              (if higher_order then [combine original] else []) @
              [reduced, unless_disproved (order_congruence true),
               unless_disproved (scalar_theory true),
               unless_disproved (order_congruence false)]
            else []
        in
          case search @ deferred_rungs deferred forms @ array_rungs of
            [] => SmtResource.budget_ladder (unless_disproved combined) last
          | first :: rest => SmtResource.budget_ladder first
              (rest @ unless_disproved combined :: last)
        end
    in
      if not changed then final ()
      else
        back (ladder false (Lib.I, Lib.I) [] SmtArithProve.prove (evaluate ())
          lowered_bags theories normalised)
        handle Feedback.HOL_ERR _ => final ()
    end

  (* The finite-collection conversion can use proved premises even below
     an opaque operation, where the skeleton sees only the outer atom. *)
  fun finite_collection_assumption premises target =
    SmtResource.with_cpu_time SmtResource.max_hypothesis_entailment_time
      (fn _ => SmtResource.raise_limit "finite_collection_assumption"
        "collection finiteness normalization timed out")
      (fn () =>
        let
          val finite = SmtReplayCanon.finite_collection_conv premises
          fun array_sets tm = (Susp.force SmtArrayProve.set_update_conv) tm
          fun attempt (accepts, after_atoms) =
            SmtReplayCanon.prove_normalized_assumption
              (SmtReplayCanon.compose
                [finite accepts, after_atoms, SmtReplayCanon.cpc_canon_conv])
              premises target
        in
          Lib.tryfind attempt
            [(SmtReplayCanon.is_finiteness, Conv.ALL_CONV),
             (pred_setSyntax.is_finite, Conv.ALL_CONV),
             (SmtReplayCanon.is_finite_bag, array_sets)]
        end) ()

  (* Applying an implication proof can introduce unused premises.
     First try Boolean simplification on the supplied theorems so the
     checked result keeps the hypotheses of the rules it used. *)
  fun close_propositional premises conclusion close theorem =
    let
      fun connective t =
        boolSyntax.is_imp_only t orelse boolSyntax.is_neg t orelse
        boolSyntax.is_conj t orelse boolSyntax.is_disj t orelse
        boolSyntax.is_cond t orelse boolSyntax.is_iff t
      val relevant = connective o Thm.concl
      val ss = boolSimps.bool_ss
      fun simplify _ [] = simpLib.SIMP_PROVE ss premises conclusion
        | simplify preceding (premise :: rest) =
            let
              fun next () = simplify (premise :: preceding) rest
            in
              if not (relevant premise) then next ()
              else
                let val proof = simpLib.SIMP_RULE ss
                  (List.revAppend (preceding, rest)) premise
                in
                  if Term.aconv (Thm.concl proof) boolSyntax.F
                  then Drule.CONTR conclusion proof else next ()
                end
            end
      (* Leave one tick for simplification after allowing for the clock's
         two ticks of rounding in the user and system counters. *)
      fun attempt () = SmtResource.try_cpu_slice
        (Time.fromReal (3.0 * SmtThreadClock.tick))
        (profile "propositional:assumptions" (simplify [])) premises
    in
      if List.exists relevant premises then
        (case Option.join (SmtResource.optional_step_metadata attempt ()) of
           SOME proof => proof
         | NONE => close theorem)
      else close theorem
    end

  (* General arithmetic reads a string atom as an arbitrary truth value.  A
     step with such atoms is a lemma about strings, so arithmetic is tried on
     it only after the string methods, the search among them. *)
  fun prove_under premises conclusion =
    let
      val target = boolSyntax.list_mk_imp (List.map Thm.concl premises,
        conclusion)
      val (theories, string_atoms, finiteness, conditional, lowered_bags,
           finite_image, set_echo) = theories_of target
      val string_steps = Susp.delay SmtStringProve.step_searches
      fun lemmas t = #lemmas (Susp.force string_steps) t
      fun search t = #search (Susp.force string_steps) t
      fun retry budget = #retry (Susp.force string_steps) budget
      val (deferred, first) =
        List.partition
          (fn theory => string_atoms andalso theory = Arithmetic) theories
      val arithmetic_leaf =
        if conditional andalso not string_atoms then prove_arithmetic_atom
        else SmtArithProve.prove
      val close = Drule.LIST_MP premises
      fun when applies name prove =
        if applies then [profile name (SmtResource.budget_rung prove)] else []
      val bag_premises =
        not (null premises) andalso List.exists (Lib.equal Bags) theories
      val unmatched_read = Susp.delay (fn () =>
        Option.join (SmtResource.optional_step_metadata
          (SmtBagProve.unmatched_membership_read premises) conclusion))
      fun count_assumption budget =
        if budget = SmtResource.Unbudgeted andalso
           (case Susp.force unmatched_read of
              SOME isolated => Option.getOpt
                (SmtResource.optional_step_metadata isolated (), false)
            | NONE => false)
        then raise ERR "count-assumption" "no premise for the isolated read"
        else SmtBagProve.count_assumption_rung premises conclusion budget
      fun project_count _ =
        let
          fun attempt () = Option.join (SmtResource.try_cpu_slice
            SmtBagProve.count_trial_time
            (SmtArrayProve.array_rung conclusion) SmtResource.Budgeted)
            handle Conv.UNCHANGED => NONE
        in
          case Option.join (SmtResource.optional_step_metadata attempt ()) of
            SOME proof => SOME proof
          | NONE => raise ERR "count-projection" "stronger array proof declined"
        end
      fun prove_finite_collection () =
        finite_collection_assumption premises conclusion
      val finite_rungs =
        if finiteness andalso List.exists
             (fn theory => theory = FloatingPoint orelse theory = Strings)
             theories then
          [profile "finite-collection"
             (SmtResource.budget_rung prove_finite_collection)]
        else if finite_image then
          [profile "finite-collection" (SmtResource.limited_rung
             SmtResource.max_split_query_time prove_finite_collection ())]
        else []
      val early =
        (if bag_premises andalso conditional andalso not string_atoms andalso
            boolSyntax.is_eq conclusion andalso
            List.exists (Lib.equal ArraysSets) theories andalso
            Option.isSome (Susp.force unmatched_read)
         then [profile "arrays/sets:count-projection" project_count]
         else []) @
        (if bag_premises then [profile "bags:count-assumption" count_assumption]
         else []) @
        finite_rungs @
        (if set_echo andalso not (null premises) then
           [profile "arrays/sets:assumption" (SmtResource.limited_rung
              SmtResource.max_split_query_time
              (SmtArrayProve.set_assumption premises) conclusion)]
         else []) @
        when (SmtRegLanProve.is_conditional_equiv conclusion)
          "strings:reglan-conditional"
          (fn () => SmtRegLanProve.rewrite_conditional conclusion) @
        when (List.exists
                (fn theory => theory = Strings orelse theory = Sequences)
                theories)
          "strings:laws"
            (fn () => SmtLawMatch.string_laws premises conclusion) @
        when (List.exists (Lib.equal Strings) theories andalso
              Option.getOpt (SmtResource.optional_step_metadata
                SmtStringProve.states_occurrence target, false))
          "strings:lemmas" (fn () => close (lemmas (target, Lib.I)))
    in
      (ladder conditional
         (close, close_propositional premises conclusion close)
         early arithmetic_leaf true lowered_bags first target
       handle Feedback.HOL_ERR _ => close (after_normalisation (search, retry)
         first deferred lowered_bags target))
      handle Feedback.HOL_ERR failure =>
        raise ERR "prove"
          ("no method proved the step; theories: " ^
           String.concatWith ", " (List.map theory_name theories) ^
           "; last method: " ^ Feedback.message_of failure)
    end

  fun prove premises target =
    SmtSeqEquations.with_cancellation_cache (prove_under premises) target

end
