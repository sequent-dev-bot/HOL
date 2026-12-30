(* Copyright (c) 2026 The HOL4 contributors. *)

(* Regular expressions are mirrored in a private datatype of hash-consed normal
   forms.  Its constructors apply the laws that identify derivatives:
   concatenations nest to the right and have no union on their left, other
   than a character set; unions and intersections are sorted and without
   duplicates.  The ranges in a union form one character set, a sorted list
   of disjoint, non-adjacent intervals.  Modulo those laws an expression has
   only finitely many derivatives (Brzozowski), so exploring derivatives ends
   without any bound on their number.

   For open expressions a propositional proof can compare the languages at
   an arbitrary word. Derivative exploration splits on the nullability of an
   opaque operand and can cancel the matching opaque heads of successors.

   Exploration builds no theorems: each normal form carries a suspended proof,
   which is forced only for results that a theorem needs.

   Normal forms share subexpressions, and written out as terms they can be
   exponentially large; so can the input, which may share subexpressions too.
   So in the proofs a compound normal form is a variable v with a definition
   v = c v1 v2, a constructor applied to the terms of its children, and every
   law is instantiated on such small terms.  Definitions that depend on the
   current character and those that do not form separate hypotheses.  In a
   closure proof only the dependent group is restored and discharged before
   binding the character.  The relation's pairs are the conjuncts of another
   hypothesis.  An operator of the input is related to its normal form by a
   theorem that mentions normal forms only, |- reglan_equiv (op v1 v2) v.
   The remaining definitions are restored and discharged together for the
   delayed theorems, and the input is related to its normal form from its
   leaves upwards by the congruence laws.  A law has all its variables
   instantiated at once, placing an expression without traversing it.  No
   inference traverses a normal form or the input written out as a tree. *)

structure SmtRegLanDecide :> SmtRegLanDecide =
struct

  open HolKernel boolLib
  open smtstringTheory

  val ERR = Feedback.mk_HOL_ERR "SmtRegLanDecide"

  val max_code = SmtLib_String_Literal.max_code_point

  (* -------------------------------------------------------------------- *)
  (* Terms                                                                *)
  (* -------------------------------------------------------------------- *)

  val reglan_ty = mk_thy_type {Thy = "smtstring", Tyop = "reglan", Args = []}

  fun const name = prim_mk_const {Thy = "smtstring", Name = name}

  val none_tm = const "reglan_none"
  val all_tm = const "reglan_all"
  val allchar_tm = const "reglan_allchar"
  val to_re_tm = const "reglan_to_re"
  val range_tm = const "reglan_range"
  val concat_tm = const "reglan_concat"
  val union_tm = const "reglan_union"
  val inter_tm = const "reglan_inter"
  val diff_tm = const "reglan_diff"
  val comp_tm = const "reglan_comp"
  val star_tm = const "reglan_star"
  val plus_tm = const "reglan_plus"
  val opt_tm = const "reglan_opt"
  val power_tm = const "reglan_power"
  val loop_tm = const "reglan_loop"
  val nullable_tm = const "re_nullable"
  val deriv_tm = const "re_deriv"
  val rel_none_tm = const "reglan_rel_none"
  val rel_pair_tm = const "reglan_rel_pair"
  val rel_union_tm = const "reglan_rel_union"
  val bisim_step_tm = const "reglan_bisim_step"
  val sim_step_tm = const "reglan_sim_step"
  val rep_tm = const "smtstr_rep"
  val string_tm = const "SmtStr"
  val string_concat_tm = const "smtstr_concat"
  val string_rev_tm = const "smtstr_rev"
  val reverse_tm = const "reglan_reverse"
  val in_re_tm = const "smt_in_re"
  val equiv_tm = const "reglan_equiv"
  val char_in_tm = const "reglan_char_in"
  val lang_tm = const "re_lang"

  val code_tm = numSyntax.term_of_int
  val max_code_tm = code_tm max_code

  fun mk_string codes =
    mk_comb (string_tm, listSyntax.mk_list (codes, numSyntax.num))

  fun mk_range_tm (a, b) =
    list_mk_comb (range_tm, [mk_string [code_tm a], mk_string [code_tm b]])

  (* Modus ponens with a law that has no hypotheses, instantiated by matching
     its antecedent.  The expressions can be large: MATCH_MP would compute the
     free variables of the instance at every step. *)
  fun mp law =
    let
      val law = SPEC_ALL law
      val (antecedent, _) = dest_imp (concl law)
    in
      fn th => MP (INST_TY_TERM (match_term antecedent (concl th)) law) th
    end

  (* A ground formula over numerals. *)
  fun ground_prove tm = EQT_ELIM (reduceLib.REDUCE_CONV tm)

  (* th, weakened to the disjunction of t and the terms of rest, one of which
     it proves *)
  fun one_of (_, []) th = th
    | one_of (t, u :: rest) th =
        if aconv t (concl th) then DISJ1 th (list_mk_disj (u :: rest))
        else DISJ2 t (one_of (u, rest) th)

  fun halves items =
    let val half = length items div 2
    in (List.take (items, half), List.drop (items, half)) end

  (* A nonempty list combined as a balanced tree. *)
  fun balanced leaf _ [item] = leaf item
    | balanced leaf join items =
        let val (l, r) = halves items
        in join (balanced leaf join l, balanced leaf join r) end

  (* The conjuncts of a conjunction built as balanced, each with the key of
     its item. *)
  fun projections conjunction (items : ('a * 'b) list) : ('a * thm) list =
    let
      fun project (th, [(key, _)], found) = (key, th) :: found
        | project (th, items, found) =
            let val (l, r) = halves items
            in
              project (CONJUNCT1 th, l, project (CONJUNCT2 th, r, found))
            end
    in
      project (conjunction, items, [])
    end

  (* The terms as the conjuncts of one hypothesis, each with its key: a
     theorem for each, by projections *)
  fun assumed (items : ('a * term) list) : ('a * thm) list =
    projections (ASSUME (balanced snd mk_conj items)) items

  val conjoined = balanced (fn th => th) (fn (l, r) => CONJ l r)

  (* Discharge the hypothesis of assumed, given its conjuncts in order. *)
  fun discharge conjuncts th = PROVE_HYP (conjoined conjuncts) th

  (* -------------------------------------------------------------------- *)
  (* Equivalence steps                                                    *)
  (* -------------------------------------------------------------------- *)

  fun equiv_lhs tm = rand (rator tm)

  val expression_var = mk_var ("r", reglan_ty)
  val word_var = mk_var ("u", listSyntax.mk_list_type numSyntax.num)
  val left_lang_var = mk_var ("x", reglan_ty)
  val right_lang_var = mk_var ("y", reglan_ty)

  fun membership r u = list_mk_comb (lang_tm, [r, u])

  fun refl tm = INST [expression_var |-> tm] reglan_equiv_refl

  (* 'mp' prepares a law when it is given it, so the laws of every step are
     given to it once *)
  val transitive = mp reglan_equiv_trans
  val equal_equiv = mp reglan_eq_imp_equiv
  val char_chosen = mp reglan_equiv_chosen
  val char_rejected = mp reglan_equiv_rejected
  (* |- v = r ==> reglan_equiv r v, and the same after a step to r *)
  val folding = mp reglan_equiv_defined
  val folding_after = mp reglan_equiv_folded

  fun trans th1 th2 = transitive (CONJ th1 th2)

  (* A law |- reglan_equiv l r instantiated so that l is the given term. *)
  fun rewr law =
    let
      val law = SPEC_ALL law
      val pattern = equiv_lhs (concl law)
    in
      fn tm => INST_TY_TERM (match_term pattern tm) law
    end

  (* A law |- A ==> reglan_equiv l r instantiated so that l is the given term
     and A the conjunction of the premises.  All variables are instantiated at
     once: a variable of an expression is not taken for one of the law, and
     the expressions are placed without being traversed. *)
  fun apply law =
    let
      val law = SPEC_ALL law
      val (antecedent, conclusion) = dest_imp (concl law)
      val l = equiv_lhs conclusion
      val pattern = mk_conj (mk_eq (l, l), antecedent)
    in
      fn tm => fn premises =>
        let
          val th = LIST_CONJ premises
          val theta =
            match_term pattern (mk_conj (mk_eq (tm, tm), concl th))
        in
          MP (INST_TY_TERM theta law) th
        end
    end

  fun cong2 law th1 th2 = mp law (CONJ th1 th2)

  (* The compound expressions among the arguments of tm and among theirs, each
     after its own. *)
  fun compound_arguments tm =
    let
      val operators =
        [concat_tm, union_tm, inter_tm, comp_tm, star_tm, loop_tm]
      fun argument arg =
        let val head = fst (strip_comb arg)
        in
          if is_comb arg andalso List.exists (same_const head) operators
          then compound_arguments arg @ [arg]
          else []
        end
    in
      List.concat (List.map argument (snd (strip_comb tm)))
    end

  (* From |- A ==> reglan_equiv l r, the law
     |- v1 = t1 /\ ... /\ A ==> reglan_equiv l' r', where each compound
     expression t among the arguments in l is written as a variable v in l
     and in r.  It takes the definitions of the operands of a normal form as
     premises, and so opens and folds them in the step that applies it. *)
  fun by_definitions law =
    let
      val law = SPEC_ALL law
      val (assumptions, th) =
        if is_imp_only (concl law) then
          (strip_conj (fst (dest_imp (concl law))), UNDISCH law)
        else ([], law)
      fun name ([], equations, th) = (List.rev equations, th)
        | name (t :: rest, equations, th) =
            let
              val v = genvar reglan_ty
              val w = genvar reglan_ty
              val equation = mk_eq (v, t)
              val th =
                SUBST [w |-> SYM (ASSUME equation)]
                  (subst [t |-> w] (concl th)) th
            in
              name (List.map (subst [t |-> v]) rest, equation :: equations, th)
            end
      val (equations, th) =
        name (compound_arguments (equiv_lhs (concl th)), [], th)
      val premises = equations @ assumptions
      val facts = CONJUNCTS (ASSUME (list_mk_conj premises))
      val n = length equations
      val th =
        List.foldl (fn (fact, th) => PROVE_HYP fact th) th
          (List.take (facts, n))
      val th =
        case List.drop (facts, n) of
          [] => th
        | others => PROVE_HYP (LIST_CONJ others) th
    in
      DISCH (list_mk_conj premises) th
    end

  (* -------------------------------------------------------------------- *)
  (* Normal forms                                                         *)
  (* -------------------------------------------------------------------- *)

  type interval = int * int

  exception Split_nullable of term

  datatype re =
    Re of {id : int, shape : shape,
           (* a variable for a compound expression *)
           term : term,
           (* what the variable stands for: the constructor applied to the
              terms of the children *)
           definition : term option,
           nullable : bool Susp.susp,
           (* the intervals, if the expression is a character set *)
           chars : interval list option,
           (* the character sets that a derivative depends on *)
           ranges : interval list list Susp.susp,
           has_opaque_derivative : bool,
           character_dependent : bool,
           nullable_thm : thm Susp.susp}
  and shape =
      Empty
    | Universal
    | Nil                              (* the empty word only *)
    | Range of int * int               (* one character of an interval *)
    | Concat of re * re
    | Union of re * re                 (* head, then larger members *)
    | Inter of re * re
    | Comp of re
    | Star of re
    | Loop of re * Arbnum.num * Arbnum.num
    (* Original syntax for guards, and the operand of a computed reversal
       when the leaf is created inside the session. *)
    | Opaque of int * term * re option
    | OpaqueDerivative of re * term

  fun id_of (Re {id, ...}) = id
  fun shape_of (Re {shape, ...}) = shape
  fun term_of (Re {term, ...}) = term
  fun definition_of (Re {definition, ...}) = definition
  fun nullable (Re {nullable, ...}) = Susp.force nullable
  fun chars_of (Re {chars, ...}) = chars
  fun ranges_of (Re {ranges, ...}) = Susp.force ranges
  fun has_opaque_derivative (Re {has_opaque_derivative, ...}) =
    has_opaque_derivative
  fun character_dependent (Re {character_dependent, ...}) =
    character_dependent
  fun nullable_thm (Re {nullable_thm, ...}) = Susp.force nullable_thm

  fun same r s = id_of r = id_of s
  fun is_opaque_derivative r =
    case shape_of r of OpaqueDerivative _ => true | _ => false
  fun opaque_append r =
    case shape_of r of
      Concat (h, t) => if is_opaque_derivative h then SOME (h, t) else NONE
    | _ => NONE

  fun is_empty r = case shape_of r of Empty => true | _ => false
  fun is_universal r = case shape_of r of Universal => true | _ => false

  (* A normal form together with the proof that it is equivalent to the
     expression it was built from. *)
  type normal = re * thm Susp.susp

  fun proved (r, p) = (r, Susp.delay p)
  fun proof_of ((_, p) : normal) = Susp.force p

  fun is_number m n = Arbnum.compare (m, n) = EQUAL

  val interval_compare = Lib.pair_compare (Int.compare, Int.compare)

  val set_compare = Lib.list_compare interval_compare

  fun merge_ranges ([], rs) = rs
    | merge_ranges (rs, []) = rs
    | merge_ranges (all_r as r :: rs, all_s as s :: ss) =
        case set_compare (r, s) of
          LESS => r :: merge_ranges (rs, all_s)
        | GREATER => s :: merge_ranges (all_r, ss)
        | EQUAL => r :: merge_ranges (rs, ss)

  fun covers code (a, b) = a <= code andalso code <= b

  type key = int list * Arbnum.num list

  val key_compare : key * key -> order =
    Lib.pair_compare
      (Lib.list_compare Int.compare, Lib.list_compare Arbnum.compare)

  fun key_of shape : key =
    case shape of
      Empty => ([0], [])
    | Universal => ([1], [])
    | Nil => ([2], [])
    | Range (a, b) => ([3, a, b], [])
    | Concat (r, s) => ([4, id_of r, id_of s], [])
    | Union (r, s) => ([5, id_of r, id_of s], [])
    | Inter (r, s) => ([6, id_of r, id_of s], [])
    | Comp r => ([7, id_of r], [])
    | Star r => ([8, id_of r], [])
    | Loop (r, i, n) => ([9, id_of r], [i, n])
    | Opaque (id, _, _) => ([10, id], [])
    | OpaqueDerivative (r, c) =>
        ([11, id_of r], if is_var c then [] else [numSyntax.dest_numeral c])

  (* The tables of one call. *)
  type session =
    {nodes : (key, re) Redblackmap.dict ref,
     opaque : (term, int) Redblackmap.dict ref,
     assignments : (term, term * bool) Redblackmap.dict,
     share_opaque : term -> term,
     character : term,
     reversals : (int, normal) Redblackmap.dict ref,
     (* concatenations, unions and intersections of two normal forms, keyed
        by the operation: a tag of a semilattice, or 2 for concatenation *)
     pairs : (key, normal) Redblackmap.dict ref,
     (* Id, character dependency, and equation, newest first. *)
     compounds : (int * bool * (term * term)) list ref,
     (* derivatives, keyed by membership in the character sets, and by the
        character if it is a given one *)
     derivs : (key, normal) Redblackmap.dict ref,
     (* facts about the characters of an interval, which pairs share *)
     facts : (key, thm) Redblackmap.dict ref,
     (* |- v = definition, by the node; built when a proof first needs one,
        when every node is made *)
     definitions : (key, thm) Redblackmap.dict option ref,
     (* the normal form of each subterm of the input, by pointer *)
     converted : normal SmtPointerTable.table,
     (* the literal words and ranges, which are evaluated once however often
        they are written *)
     leaves : (term, normal) Redblackmap.dict ref,
     (* the theorems about normal forms that the input needs, newest first,
        each with the place for its instance at the expressions *)
     links : (thm option ref * thm Susp.susp) list ref,
     (* Residual words and opaque inputs are placed in one instantiation. *)
     parameters : (term, term) Lib.subst ref}

  fun session_for character share_opaque assignments : session =
    {nodes = ref (Redblackmap.mkDict key_compare),
     opaque = ref (Redblackmap.mkDict (SmtReplayTermBridge.new_term_order ())),
     assignments = assignments,
     share_opaque = share_opaque,
     character = character,
     reversals = ref (Redblackmap.mkDict Int.compare),
     pairs = ref (Redblackmap.mkDict key_compare),
     compounds = ref [],
     derivs = ref (Redblackmap.mkDict key_compare),
     facts = ref (Redblackmap.mkDict key_compare),
     definitions = ref NONE,
     converted = SmtReplayCanon.new_pointer_table (),
     leaves = ref (Redblackmap.mkDict Term.compare),
     links = ref [],
     parameters = ref []}

  fun new_session share = session_for (genvar numSyntax.num) share

  fun compound_groups (s : session) =
    List.partition #2 (!(#compounds s))

  fun memo table key compute =
    case Redblackmap.peek (!table, key) of
      SOME value => value
    | NONE =>
        let val value = compute ()
        in table := Redblackmap.insert (!table, key, value); value end

  (* |- v = definition, for the compound node of the id *)
  fun definition_at (s : session) id =
    let
      val table =
        case !(#definitions s) of
          SOME table => table
        | NONE =>
            let
              val (dependent, independent) = compound_groups s
              fun hypotheses [] = []
                | hypotheses entries = assumed
                    (List.map (fn (id, _, eq) => (id, mk_eq eq)) entries)
              val table =
                List.foldl (fn ((id, th), table) =>
                  Redblackmap.insert (table, ([id], []), th))
                  (Redblackmap.mkDict key_compare)
                  (hypotheses dependent @ hypotheses independent)
            in
              #definitions s := SOME table; table
            end
    in
      Redblackmap.find (table, ([id], []))
    end

  (* |- term_of r = its definition, for a compound r *)
  fun definition s r = definition_at s (id_of r)

  (* |- reglan_equiv its definition r, for a compound r; r itself for a
     leaf *)
  fun folded s r =
    case definition_of r of
      NONE => refl (term_of r)
    | SOME _ => folding (definition s r)

  (* th, a theorem |- reglan_equiv l t where t is r or its definition, as one
     about r *)
  fun into s r th =
    if aconv (rand (concl th)) (term_of r) then th
    else folding_after (CONJ (definition s r) th)

  (* the result of a constructor that keeps its operands *)
  fun unchanged s r = proved (r, fn () => folded s r)

  (* the result of a law that rewrites tm *)
  fun by_law s (r, law, tm) = proved (r, fn () => into s r (rewr law tm))

  (* |- re_nullable r = T or F, from the theorems of the children of r.
     They are looked up: rewriting with them would build a net. *)
  fun nullability s (id, term, definition) children () =
    let
      val facts = List.map nullable_thm children
      fun child t =
        case List.find (fn th => aconv (lhs (concl th)) t) facts of
          SOME th => th
        | NONE => raise ERR "nullability" "not a child"
      val conv =
        PURE_ONCE_REWRITE_CONV [re_nullable_def] THENC
        ONCE_DEPTH_CONV child THENC
        PURE_REWRITE_CONV [REFL_CLAUSE] THENC
        reduceLib.REDUCE_CONV
    in
      case definition of
        NONE => conv (mk_comb (nullable_tm, term))
      | SOME tm =>
          TRANS (AP_TERM nullable_tm (definition_at s id))
            (conv (mk_comb (nullable_tm, tm)))
    end

  fun unsupported_derivative () =
    raise ERR "derivative" "unpaired derivative of an opaque regexp"

  fun assume_nullable (s : session) original =
    case Redblackmap.peek (#assignments s, original) of
      SOME (_, value) => value
    | NONE => raise Split_nullable original

  fun nullable_guard (s : session) original term =
    let val test = mk_comb (nullable_tm, term) in
      if assume_nullable s original then EQT_INTRO (ASSUME test)
      else EQF_INTRO (ASSUME (mk_neg test))
    end


  fun node (s : session) shape =
    memo (#nodes s) (key_of shape) (fn () =>
      let
        fun app1 c r = mk_comb (c, term_of r)
        fun app2 c (r, t) = list_mk_comb (c, [term_of r, term_of t])
        val (tm, empty_word, children) =
          case shape of
            Empty => (none_tm, (fn () => false), [])
          | Universal => (all_tm, (fn () => true), [])
          | Nil => (mk_comb (to_re_tm, mk_string []), (fn () => true), [])
          | Range (a, b) =>
              (if a = 0 andalso b = max_code then allchar_tm
               else mk_range_tm (a, b), (fn () => false), [])
          | Concat (r, t) =>
              (app2 concat_tm (r, t), (fn () => nullable r andalso nullable t),
               [r, t])
          | Union (r, t) =>
              (app2 union_tm (r, t), (fn () => nullable r orelse nullable t),
               [r, t])
          | Inter (r, t) =>
              (app2 inter_tm (r, t), (fn () => nullable r andalso nullable t),
               [r, t])
          | Comp r => (app1 comp_tm r, (fn () => not (nullable r)), [r])
          | Star r => (app1 star_tm r, (fn () => true), [r])
          | Loop (r, i, n) =>
              (list_mk_comb (loop_tm,
                 [term_of r, numSyntax.mk_numeral i, numSyntax.mk_numeral n]),
               (fn () => is_number Arbnum.zero i orelse nullable r), [r])
          | Opaque (_, original, operand) =>
              let
                val (body, children) = case operand of
                  NONE => (original, [])
                | SOME r => (app1 reverse_tm r, [r])
              in (body, fn () => assume_nullable s original, children) end
          | OpaqueDerivative (r, c) =>
              (list_mk_comb (deriv_tm, [c, term_of r]),
               unsupported_derivative, [r])
        val chars =
          case shape of
            Range interval => SOME [interval]
          | Union (r, t) =>
              (case (shape_of r, chars_of t) of
                 (Range interval, SOME intervals) =>
                   SOME (interval :: intervals)
               | _ => NONE)
          | _ => NONE
        fun ranges () =
          case (chars, shape) of
            (SOME intervals, _) => [intervals]
          | (NONE, Concat (r, t)) =>
              if nullable r then merge_ranges (ranges_of r, ranges_of t)
              else ranges_of r
          | _ =>
              List.foldl (fn (r, sets) => merge_ranges (ranges_of r, sets))
                [] children
        val id = Redblackmap.numItems (!(#nodes s))
        val dependent =
          (case shape of OpaqueDerivative (_, c) => is_var c | _ => false)
          orelse List.exists character_dependent children
        val (term, definition) =
          if not (List.null children) then
            let val v = genvar reglan_ty
            in
              #compounds s := (id, dependent, (v, tm)) :: !(#compounds s);
              (v, SOME tm)
            end
          else
            case shape of
              Opaque _ =>
                if is_comb tm then
                  let val name = genvar reglan_ty
                  in
                    #parameters s := (name |-> tm) :: !(#parameters s);
                    (name, NONE)
                  end
                else (tm, NONE)
            | _ => (tm, NONE)
      in
        Re {id = id, shape = shape, term = term, definition = definition,
            nullable = Susp.delay empty_word, chars = chars,
            character_dependent = dependent,
            ranges = Susp.delay ranges,
            has_opaque_derivative =
              (case shape of OpaqueDerivative _ => true
               | _ => List.exists has_opaque_derivative children),
            nullable_thm = Susp.delay
              (case shape of
                 Opaque (_, original, _) =>
                   (fn () => nullable_guard s original term)
               | OpaqueDerivative _ => unsupported_derivative
               | _ => nullability s (id, term, definition) children)}
      end)

  (* -------------------------------------------------------------------- *)
  (* The order of operands                                                *)
  (* -------------------------------------------------------------------- *)

  (* The body, upper bound and continuation of L{0,k} or L{0,k} . t *)
  fun bounded_loop r =
    let
      fun from_zero r =
        case shape_of r of
          Loop (body, i, k) =>
            if is_number Arbnum.zero i then SOME (body, k) else NONE
        | _ => NONE
    in
      case shape_of r of
        Concat (h, t) =>
          Option.map (fn (body, k) => (body, k, SOME t)) (from_zero h)
      | _ => Option.map (fn (body, k) => (body, k, NONE)) (from_zero r)
    end

  (* The factor of a normal form that two unions are merged by, and what
     follows it.  A character set or a loop from zero counts as followed by
     nothing, so that all of them come first. *)
  fun parts r : re option * re option =
    case shape_of r of
      Concat (h, t) => (SOME t, SOME h)
    | _ =>
        if Option.isSome (chars_of r) orelse Option.isSome (bounded_loop r)
        then (NONE, SOME r)
        else (SOME r, NONE)

  (* What a factor is compared by: kind, intervals, operands, numbers. *)
  fun view r : int * interval list * re list * Arbnum.num list =
    case (chars_of r, bounded_loop r) of
      (SOME intervals, _) => (0, intervals, [], [])
    | (NONE, SOME (body, k, NONE)) => (1, [], [body], [k])
    | _ =>
        case shape_of r of
          Empty => (2, [], [], [])
        | Universal => (3, [], [], [])
        | Nil => (4, [], [], [])
        | Range interval => (0, [interval], [], [])
        | Concat (h, t) => (5, [], [h, t], [])
        | Union (h, t) => (6, [], [h, t], [])
        | Inter (h, t) => (7, [], [h, t], [])
        | Comp y => (8, [], [y], [])
        | Star y => (9, [], [y], [])
        | Loop (y, i, n) => (10, [], [y], [i, n])
        | Opaque (id, _, _) => (11, [], [], [Arbnum.fromInt id])
        | OpaqueDerivative (r, c) =>
            (12, [], [r], if is_var c then [] else [numSyntax.dest_numeral c])

  (* A total order that depends on the expressions only.  Expressions are
     compared by what follows their first factor and then by that factor, so
     that x . t comes next to t, and L{0,i} . t next to L{0,k} . t: the
     operands of a union that combine are neighbours, and meet when two unions
     are merged.  Larger numbers come first.  Normal forms are shared, so a
     comparison follows one path down to the first difference. *)
  fun compare_normal (r, t) =
    if same r t then EQUAL
    else
      case (opaque_append r, opaque_append t) of
        (SOME (h, tail), SOME (k, tail')) =>
          (case Int.compare (id_of h, id_of k) of
             EQUAL => compare_normal (tail, tail')
           | order => order)
      | (SOME _, NONE) => GREATER
      | (NONE, SOME _) => LESS
      | _ =>
          (case (parts r, parts t) of
             ((SOME _, NONE), (SOME _, NONE)) => compare_factor (r, t)
           | ((rest1, first1), (rest2, first2)) =>
               (case Portable.option_compare compare_normal (rest1, rest2) of
                  EQUAL =>
                    Portable.option_compare compare_factor (first1, first2)
                | order => order))

  and compare_factor (r, t) =
    if same r t then EQUAL
    else
      let
        val (kind1, sets1, operands1, numbers1) = view r
        val (kind2, sets2, operands2, numbers2) = view t
        fun next EQUAL compare = compare ()
          | next order _ = order
      in
        next (Int.compare (kind1, kind2)) (fn () =>
          next (set_compare (sets1, sets2)) (fn () =>
            next (Lib.list_compare compare_normal (operands1, operands2))
              (fn () => Lib.list_compare Arbnum.compare (numbers2, numbers1))))
      end

  (* -------------------------------------------------------------------- *)
  (* Constructors                                                         *)
  (* -------------------------------------------------------------------- *)

  fun range s (a, b) : normal =
    let
      val raw = mk_range_tm (a, b)
      fun bound c = numSyntax.mk_leq (code_tm c, max_code_tm)
    in
      if b < a then
        proved (node s Empty, fn () =>
          mp reglan_equiv_range_reversed
            (ground_prove
               (list_mk_conj
                  [numSyntax.mk_less (code_tm b, code_tm a), bound a,
                   bound b])))
      else if a = 0 andalso b = max_code then
        by_law s (node s (Range (a, b)), reglan_equiv_range_full, raw)
      else unchanged s (node s (Range (a, b)))
    end

  (* Unions, intersections and character sets are sorted operand lists, built
     from the right by join.  split takes the first operand off a list, and
     two operands for which join gives one normal form are combined. *)
  datatype semilattice =
    Semilattice of
      {tag : int, operator : term, join_shape : re * re -> shape,
       split : re -> re * re option,
       join : session -> (re * re -> normal) -> re * re -> normal option,
       unit : shape, zero : shape,
       cong : thm, comm : thm, idem : thm,
       (* laws by definitions: of the first operand, the second or both *)
       assoc : thm, assoc_back : thm, left_comm : thm,
       gather : thm, gather_left : thm,
       unit_left : thm, unit_right : thm, zero_left : thm, zero_right : thm}

  (* The union or intersection of two normal forms: a merge of their sorted
     operand lists.  The proofs open an operand, replace it by its
     definition, where a law splits it. *)
  fun combine s (lattice as Semilattice l) (x, y) : normal =
    memo (#pairs s) ([#tag l, id_of x, id_of y], []) (fn () =>
      let
        fun mk (a, b) = list_mk_comb (#operator l, [a, b])
        val raw = mk (term_of x, term_of y)
        val unit = node s (#unit l)
        val zero = node s (#zero l)
        fun law (r, th) = by_law s (r, th, raw)
      in
        if same x unit then law (y, #unit_left l)
        else if same y unit then law (x, #unit_right l)
        else if same x zero then law (zero, #zero_left l)
        else if same y zero then law (zero, #zero_right l)
        else
          let
            val (hx, tx) = #split l x
            val (hy, ty) = #split l y
            (* the list q, extended by the operands of t *)
            fun extend ((q, q_proof : unit -> thm), NONE) = (q, q_proof)
              | extend ((q, q_proof), SOME t) =
                  let val r = combine s lattice (q, t)
                  in
                    (#1 r, fn () =>
                      trans
                        (cong2 (#cong l) (q_proof ()) (refl (term_of t)))
                        (proof_of r))
                  end
            (* the first operands give m: gather them, then add the rest *)
            fun joined (m : normal) =
              let
                val rearrange =
                  case (tx, ty) of
                    (NONE, NONE) => NONE
                  | (SOME _, NONE) =>
                      SOME (fn () =>
                        apply (#gather_left l) raw [definition s x])
                  | (NONE, SOME _) =>
                      SOME (fn () =>
                        apply (#assoc_back l) raw [definition s y])
                  | (SOME _, SOME _) =>
                      SOME (fn () =>
                        apply (#gather l) raw
                          [definition s x, definition s y])
                val (r, r_proof) =
                  extend (extend ((#1 m, fn () => proof_of m), tx), ty)
              in
                case rearrange of
                  NONE => proved (r, r_proof)
                | SOME step =>
                    proved (r, fn () => trans (step ()) (r_proof ()))
              end
            (* h joined to the result of merging the rest, after the law has
               taken h out of the operand *)
            fun below (law, operand) h (rest, rest') =
              let
                val tail as (m, _) = combine s lattice (rest, rest')
                val r = node s (#join_shape l (h, m))
              in
                proved (r, fn () =>
                  into s r
                    (trans (apply law raw [definition s operand])
                       (cong2 (#cong l) (refl (term_of h)) (proof_of tail))))
              end
            val first =
              if same hx hy then
                SOME (by_law s (hx, #idem l, mk (term_of hx, term_of hx)))
              else #join l s (combine s lattice) (hx, hy)
          in
            case first of
              SOME m => joined m
            | NONE =>
                if compare_normal (hx, hy) = LESS then
                  case tx of
                    NONE => unchanged s (node s (#join_shape l (x, y)))
                  | SOME tx => below (#assoc l, x) hx (tx, y)
                else
                  case ty of
                    NONE =>
                      law (node s (#join_shape l (y, x)), #comm l)
                  | SOME ty =>
                      below (#left_comm l, y) hy (x, ty)
          end
      end)

  fun split_union r =
    case shape_of r of Union (h, t) => (h, SOME t) | _ => (r, NONE)

  val union_assoc = by_definitions reglan_equiv_union_assoc
  val union_assoc_back =
    by_definitions (mp reglan_equiv_sym reglan_equiv_union_assoc)
  val union_left_comm = by_definitions reglan_equiv_union_left_comm
  val union_gather = by_definitions reglan_equiv_union_gather
  val union_gather_left = by_definitions reglan_equiv_union_gather_left

  fun union_like (tag, split, join) =
    Semilattice
      {tag = tag, operator = union_tm, join_shape = Union, split = split,
       join = join, unit = Empty, zero = Universal,
       cong = reglan_union_equiv, comm = reglan_equiv_union_comm,
       idem = reglan_equiv_union_idem,
       assoc = union_assoc, assoc_back = union_assoc_back,
       left_comm = union_left_comm, gather = union_gather,
       gather_left = union_gather_left,
       unit_left = reglan_equiv_union_none_left,
       unit_right = reglan_equiv_union_none_right,
       zero_left = reglan_equiv_union_universal_left,
       zero_right = reglan_equiv_union_universal_right}

  (* Two intervals that overlap or touch are one. *)
  fun join_ranges s (x, y) : normal option =
    case (shape_of x, shape_of y) of
      (Range (a, b), Range (c, d)) =>
        if c > b + 1 orelse a > d + 1 then NONE
        else
          let
            val (lo, hi) = (Int.min (a, c), Int.max (b, d))
            val m = range s (lo, hi)
            (* the full set is written reglan_allchar *)
            fun as_range r (a, b) =
              if a = 0 andalso b = max_code then
                mp reglan_equiv_sym reglan_equiv_range_full
              else refl (term_of r)
            fun leq (i, j) = numSyntax.mk_leq (code_tm i, code_tm j)
            fun successor i =
              numSyntax.mk_plus (code_tm i, numSyntax.term_of_int 1)
          in
            SOME (proved (#1 m, fn () =>
              trans
                (cong2 reglan_union_equiv (as_range x (a, b))
                   (as_range y (c, d)))
                (trans
                   (mp reglan_equiv_union_ranges
                      (ground_prove
                         (list_mk_conj
                            [numSyntax.mk_leq (code_tm c, successor b),
                             numSyntax.mk_leq (code_tm a, successor d),
                             leq (a, b), leq (c, d),
                             leq (b, max_code), leq (d, max_code),
                             mk_eq (code_tm lo,
                                    numSyntax.mk_min (code_tm a, code_tm c)),
                             mk_eq (code_tm hi,
                                    numSyntax.mk_max (code_tm b,
                                                      code_tm d))])))
                   (proof_of m))))
          end
    | _ => NONE

  val chars_lattice =
    union_like (3, split_union, fn s => fn _ => join_ranges s)

  (* Of two loops of one expression from zero, followed by the same, the
     longer one absorbs the shorter one. *)
  val (loop_absorbs, followed_loop_absorbs) =
    let
      val (assumption, _) = dest_imp (concl (SPEC_ALL reglan_equiv_union_loop))
      val both = UNDISCH (SPEC_ALL reglan_equiv_union_loop)
      fun law th = by_definitions (DISCH assumption (SPEC_ALL th))
    in
      (law (CONJUNCT1 both), law (CONJUNCT2 both))
    end

  fun join_loops s (x, y) : normal option =
    case (bounded_loop x, bounded_loop y) of
      (SOME (body, i, t), SOME (body', k, t')) =>
        if same body body' andalso
           (case (t, t') of
              (NONE, NONE) => true
            | (SOME t, SOME t') => same t t'
            | _ => false)
        then
          let
            (* the definitions of r, the loop or that loop followed by its
               rest *)
            fun loop_definitions r =
              case shape_of r of
                Concat (h, _) => [definition s h, definition s r]
              | _ => [definition s r]
            fun absorb (shorter, longer) (i, k) () =
              apply
                (if Option.isSome t then followed_loop_absorbs
                 else loop_absorbs)
                (list_mk_comb (union_tm, [term_of shorter, term_of longer]))
                (loop_definitions shorter @ loop_definitions longer @
                 [ground_prove
                    (numSyntax.mk_leq
                       (numSyntax.mk_numeral i, numSyntax.mk_numeral k))])
          in
            SOME
              (if Arbnum.<= (i, k) then proved (y, absorb (x, y) (i, k))
               else
                 proved (x, fn () =>
                   trans
                     (rewr reglan_equiv_union_comm
                        (list_mk_comb (union_tm, [term_of x, term_of y])))
                     (absorb (y, x) (k, i) ())))
          end
        else NONE
    | _ => NONE

  val factor_opaque = by_definitions reglan_equiv_union_concat

  (* Group the summands with one opaque head, so the successor comparison
     needs a single pair of tails for that head. *)
  fun join_opaque s merge (x, y) =
    case (opaque_append x, opaque_append y) of
      (SOME (h, t), SOME (k, u)) =>
        if same h k then
          let
            val joined = merge (t, u)
            val result = node s (Concat (h, #1 joined))
            val raw = list_mk_comb (union_tm, [term_of x, term_of y])
          in
            SOME (proved (result, fn () => into s result
              (trans (apply factor_opaque raw [definition s x, definition s y])
                     (cong2 reglan_concat_equiv (refl (term_of h))
                        (proof_of joined)))))
          end
        else NONE
    | _ => NONE

  (* The ranges of a union are one operand of it, a character set. *)
  val union_lattice =
    union_like
      (0,
       fn r =>
         if Option.isSome (chars_of r) then (r, NONE) else split_union r,
       fn s => fn merge => fn (x, y) =>
         if Option.isSome (chars_of x) andalso Option.isSome (chars_of y) then
           SOME (combine s chars_lattice (x, y))
         else
           case join_opaque s merge (x, y) of
             NONE => join_loops s (x, y)
           | joined => joined)

  val inter_lattice =
    Semilattice
      {tag = 1, operator = inter_tm, join_shape = Inter,
       split = fn r =>
         case shape_of r of Inter (h, t) => (h, SOME t) | _ => (r, NONE),
       join = fn _ => fn _ => fn _ => NONE, unit = Universal, zero = Empty,
       cong = reglan_inter_equiv, comm = reglan_equiv_inter_comm,
       idem = reglan_equiv_inter_idem,
       assoc = by_definitions reglan_equiv_inter_assoc,
       assoc_back =
         by_definitions (mp reglan_equiv_sym reglan_equiv_inter_assoc),
       left_comm = by_definitions reglan_equiv_inter_left_comm,
       gather = by_definitions reglan_equiv_inter_gather,
       gather_left = by_definitions reglan_equiv_inter_gather_left,
       unit_left = reglan_equiv_inter_universal_left,
       unit_right = reglan_equiv_inter_universal_right,
       zero_left = reglan_equiv_inter_none_left,
       zero_right = reglan_equiv_inter_none_right}

  fun union s = combine s union_lattice
  fun inter s = combine s inter_lattice

  (* The normal form of a binary operation whose operands are given with
     their own proofs. *)
  fun of_operands cong build (a : normal, b : normal) : normal =
    let val c = build (#1 a, #1 b)
    in
      proved (#1 c, fn () =>
        trans (cong2 cong (proof_of a) (proof_of b)) (proof_of c))
    end

  fun union_of s = of_operands reglan_union_equiv (union s)

  val concat_assoc = by_definitions reglan_equiv_concat_assoc
  val concat_union = by_definitions reglan_equiv_concat_union

  fun concat s (x, y) : normal =
    memo (#pairs s) ([2, id_of x, id_of y], []) (fn () =>
      let
        val raw = list_mk_comb (concat_tm, [term_of x, term_of y])
        fun law (r, th) = by_law s (r, th, raw)
      in
        case (shape_of x, shape_of y) of
          (Empty, _) => law (x, reglan_equiv_concat_none_left)
        | (_, Empty) => law (y, reglan_equiv_concat_none_right)
        | (Nil, _) => law (y, reglan_equiv_concat_nil_left)
        | (OpaqueDerivative _, Nil) => unchanged s (node s (Concat (x, y)))
        | (_, Nil) => law (x, reglan_equiv_concat_nil_right)
        | (Concat (x1, x2), _) =>
            let
              val inner = concat s (x2, y)
              val outer = concat s (x1, #1 inner)
            in
              proved (#1 outer, fn () =>
                trans (apply concat_assoc raw [definition s x])
                  (trans
                     (cong2 reglan_concat_equiv (refl (term_of x1))
                        (proof_of inner))
                     (proof_of outer)))
            end
        | (Union (h, t), _) =>
            if Option.isSome (chars_of x) then
              unchanged s (node s (Concat (x, y)))
            else
              let val split = union_of s (concat s (h, y), concat s (t, y))
              in
                proved (#1 split, fn () =>
                  trans (apply concat_union raw [definition s x])
                    (proof_of split))
              end
        | _ => unchanged s (node s (Concat (x, y)))
      end)

  val comp_comp = by_definitions reglan_equiv_comp_comp
  val star_star = by_definitions reglan_equiv_star_star
  val loop_star = by_definitions reglan_equiv_loop_star

  fun comp s x : normal =
    let
      val raw = mk_comb (comp_tm, term_of x)
      fun law (r, th) = by_law s (r, th, raw)
    in
      case shape_of x of
        Comp y =>
          proved (y, fn () => apply comp_comp raw [definition s x])
      | Empty => law (node s Universal, reglan_equiv_comp_none)
      | Universal => law (node s Empty, reglan_equiv_comp_universal)
      | _ => unchanged s (node s (Comp x))
    end

  fun star s x : normal =
    let
      val raw = mk_comb (star_tm, term_of x)
      fun law (r, th) = by_law s (r, th, raw)
      fun universal th = law (node s Universal, th)
    in
      case shape_of x of
        Star _ =>
          proved (x, fn () => apply star_star raw [definition s x])
      | Empty => law (node s Nil, reglan_equiv_star_none)
      | Nil => law (x, reglan_equiv_star_epsilon)
      | Universal => universal reglan_equiv_star_universal
      | Range (a, b) =>
          if a = 0 andalso b = max_code then
            universal reglan_equiv_star_allchar
          else unchanged s (node s (Star x))
      | _ => unchanged s (node s (Star x))
    end

  fun loop s (x, i, n) : normal =
    let
      val i_tm = numSyntax.mk_numeral i
      val n_tm = numSyntax.mk_numeral n
      val raw = list_mk_comb (loop_tm, [term_of x, i_tm, n_tm])
      fun law (r, th) = by_law s (r, th, raw)
    in
      if Arbnum.< (n, i) then
        proved (node s Empty, fn () =>
          apply reglan_equiv_loop_empty raw
            [ground_prove (numSyntax.mk_less (n_tm, i_tm))])
      else if is_number Arbnum.zero n then
        law (node s Nil, reglan_equiv_loop_zero)
      else if (case shape_of x of Star _ => true | _ => false) then
        proved (x, fn () =>
          apply loop_star raw
            [definition s x,
             ground_prove
               (numSyntax.mk_less (numSyntax.term_of_int 0, n_tm)),
             ground_prove (numSyntax.mk_leq (i_tm, n_tm))])
      else if nullable x andalso not (is_number Arbnum.zero i) then
        let val lower = loop s (x, Arbnum.zero, n)
        in
          proved (#1 lower, fn () =>
            trans
              (apply reglan_equiv_loop_nullable raw
                 [EQT_ELIM (nullable_thm x),
                  ground_prove (numSyntax.mk_leq (i_tm, n_tm))])
              (proof_of lower))
        end
      else if is_number Arbnum.one i andalso is_number Arbnum.one n then
        law (x, reglan_equiv_loop_once)
      else unchanged s (node s (Loop (x, i, n)))
    end

  (* A theorem about normal forms that a proof about the input needs: its
     instance at the expressions, once the session is concluded. *)
  fun later (s : session) proof =
    let val instance = ref NONE
    in
      #links s := (instance, proof) :: !(#links s);
      fn () => valOf (!instance)
    end

  (* Restore a group of shared definitions from children to parents.
     Variables from the other group remain named. *)
  fun restore_compounds inputs compounds th =
    let
      fun written full tm =
        if is_comb tm then
          mk_comb (written full (rator tm), written full (rand tm))
        else
          case Redblackmap.peek (full, tm) of SOME e => e | NONE => tm
      val originals = List.foldl (fn ({redex, residue}, full) =>
        Redblackmap.insert (full, redex, residue))
        (Redblackmap.mkDict Term.compare) inputs
      val (_, theta, dependent, independent) =
        List.foldr (fn ((_, depends, (v, tm)), (full, theta, yes, no)) =>
          let
            val e = written full tm
            val (yes, no) = if depends then (e :: yes, no) else (yes, e :: no)
          in
            (Redblackmap.insert (full, v, e), (v |-> e) :: theta, yes, no)
          end)
          (originals, [], [], []) compounds
      fun remove [] th = th
        | remove expressions th = discharge (List.map REFL expressions) th
    in
      remove independent (remove dependent (INST (inputs @ theta) th))
    end

  (* Restore all remaining definitions for the delayed theorems together. *)
  fun conclude (s : session) =
    case !(#links s) of
      [] => ()
    | links =>
        let
          val proofs = List.map (Susp.force o #2) links
          val th = restore_compounds (!(#parameters s)) (!(#compounds s))
            (conjoined proofs)
        in
          List.app (fn (instance, th) => instance := SOME th)
            (projections th links)
        end

  (* -------------------------------------------------------------------- *)
  (* Conversion of terms                                                  *)
  (* -------------------------------------------------------------------- *)

  (* A subterm in an error message, by its head: written out, it can be
     exponentially large. *)
  fun described tm =
    let
      val (head, args) = strip_comb tm
    in
      if is_var head then "the variable " ^ fst (dest_var head)
      else if null args then term_to_string head
      else "an application of " ^ term_to_string head
    end

  (* The code points of a literal string, with |- smtstr_rep t = [...]. *)
  fun literal t =
    let
      val th = SmtReplayCanon.ground_reduce_conv (mk_comb (rep_tm, t))
      val (codes, _) = listSyntax.dest_list (rhs (concl th))
        handle HOL_ERR _ =>
          raise ERR "literal" ("not a literal string: " ^ described t)
    in
      (List.map numSyntax.int_of_term codes, th)
    end

  (* reglan_to_re t, given |- smtstr_rep t = [codes] *)
  fun word s (t, codes, rep) : normal =
    case codes of
      [] =>
        proved (node s Nil, fn () => mp reglan_equiv_to_re_nil rep)
    | c :: rest =>
        let
          val cons = mp reglan_equiv_to_re_cons rep
          val (step, facts) = CONJ_PAIR cons
          val tail_rep = CONJUNCT1 facts
          val next = word s (rand (lhs (concl tail_rep)), rest, tail_rep)
          val first = range s (c, c)
          val joined = concat s (#1 first, #1 next)
        in
          proved (#1 joined, fn () =>
            trans step
              (trans (cong2 reglan_concat_equiv (proof_of first)
                        (proof_of next))
                 (proof_of joined)))
        end

  fun not_one_long t =
    mk_neg
      (mk_eq (listSyntax.mk_length (mk_comb (rep_tm, t)),
              numSyntax.term_of_int 1))

  fun range_of_strings s (tm, lo, hi) : normal =
    let
      val (lo_codes, lo_rep) = literal lo
      val (hi_codes, hi_rep) = literal hi
    in
      case (lo_codes, hi_codes) of
        ([a], [b]) =>
          let val bounds = range s (a, b)
          in
            proved (#1 bounds, fn () =>
              trans
                (CONJUNCT1 (mp reglan_equiv_range_literal
                              (CONJ lo_rep hi_rep)))
                (proof_of bounds))
          end
      | _ =>
          proved (node s Empty, fn () =>
            apply reglan_equiv_range_length tm
              [EQT_ELIM
                 ((PURE_REWRITE_CONV [lo_rep, hi_rep] THENC
                   computeLib.EVAL_CONV)
                    (mk_disj (not_one_long lo, not_one_long hi)))])
    end

  fun control tm =
    if numSyntax.is_numeral tm orelse
       SmtReplayImport.has_free_variables_dag tm then REFL tm
    else SmtReplayCanon.ground_reduce_conv tm

  (* The normal form of an expression of the input, with the proof that the
     expression, as it is given, is equivalent to it.  The proofs are forced
     after the session is concluded. *)
  fun opaque_node (s : session) original operand =
    let
      val shared = #share_opaque s original
      val canonical = case Redblackmap.peek (#assignments s, shared) of
          SOME (term, _) => term
        | NONE => shared
      val key = memo (#opaque s) canonical
        (fn () => Redblackmap.numItems (!(#opaque s)))
    in
      node s (Opaque (key, canonical, operand))
    end

  fun opaque s tm =
    let
      val r = opaque_node s tm NONE
      val name = term_of r
      val proof =
        if is_comb tm then later s (Susp.delay (fn () => refl name))
        else fn () => refl name
      fun prove () =
        if Portable.pointer_eq (tm, name) then refl tm
        else
          let
            val theorem = proof ()
            val target = list_mk_comb (equiv_tm, [tm, rand (concl theorem)])
          in SmtReplayTermBridge.align_conclusion target theorem end
    in
      proved (r, prove)
    end

  fun opaque_original r =
    case shape_of r of
      Opaque (_, original, _) => original
    | OpaqueDerivative (operand, code) =>
        list_mk_comb (deriv_tm, [code, opaque_original operand])
    | _ => raise ERR "opaque_original" "not an opaque state"

  (* -------------------------------------------------------------------- *)
  (* Derivatives                                                          *)
  (* -------------------------------------------------------------------- *)

  fun char_in_at chr (a, b) =
    list_mk_comb (char_in_tm, [code_tm a, code_tm b, chr])

  (* The character derived by: a variable or a numeral, the sets it lies in,
     and the proofs of the facts about it. *)
  type character =
    {term : term, member : interval list -> bool, holds : term -> thm}

  (* The symbolic character of a class, with its properties assumed. *)
  fun any_character (s : session) member : character =
    {term = #character s, member = member, holds = ASSUME}

  val deriv_chars = by_definitions reglan_deriv_chars
  val deriv_concat_nullable = by_definitions reglan_deriv_concat_nullable
  val deriv_concat_strict = by_definitions reglan_deriv_concat_strict
  val deriv_union = by_definitions reglan_deriv_union
  val deriv_inter = by_definitions reglan_deriv_inter
  val deriv_comp = by_definitions reglan_deriv_comp
  val deriv_star = by_definitions reglan_deriv_star
  val deriv_loop = by_definitions reglan_deriv_loop

  val given_conv =
    DEPTH_CONV (REWR_CONV reglan_char_in_def) THENC reduceLib.REDUCE_CONV

  fun given_character code : character =
    {term = code_tm code,
     member = List.exists (covers code),
     holds = EQT_ELIM o given_conv}

  (* x, and which of its character sets a character lies in: the derivative
     of x depends on nothing else about the character *)
  fun class_of member x =
    id_of x :: List.map (fn r => if member r then 1 else 0) (ranges_of x)

  (* The derivative of x by a character c <= max_code.  For the variable
     char_var the facts about it are among the hypotheses of the proof. *)
  fun deriv (s : session) (c : character) x : normal =
    let
      val key =
        (class_of (#member c) x,
         if is_var (#term c) then []
         else [numSyntax.dest_numeral (#term c)])
    in
      memo (#derivs s) key (fn () => derivative s c x)
    end

  and derivative s (c : character) x : normal =
    let
      val {term = chr, member, holds} = c
      val char_var = #character s
      fun derivative_of tm = list_mk_comb (deriv_tm, [chr, tm])
      val raw = derivative_of (term_of x)
      val d = deriv s c
      fun valid () = holds (numSyntax.mk_leq (chr, max_code_tm))
      fun law (r, th) = proved (r, fn () => into s r (rewr th raw))
      (* a step by a derivative law into the constructor's raw form, then the
         normalisation of that form *)
      fun after (result : normal) step =
        proved (#1 result, fn () => trans (step ()) (proof_of result))
      fun both build lemma (y, z) =
        let val (p, q) = (d y, d z)
        in
          after (build (#1 p, #1 q))
            (fn () =>
               apply lemma raw [definition s x, proof_of p, proof_of q])
        end
      (* |- the derivative of the character set r is the empty word if c is
         in one of its intervals, else nothing *)
      fun of_set r =
        case shape_of r of
          Range (a, b) =>
            (* a range is closed, so this theorem has no hypotheses and is
               made for any character once *)
            INST [char_var |-> chr]
              (memo (#facts s) ([2, id_of r], []) (fn () =>
                 apply reglan_deriv_range
                   (list_mk_comb (deriv_tm, [char_var, term_of r]))
                   [ground_prove (numSyntax.mk_leq (code_tm a, max_code_tm)),
                    ground_prove
                      (numSyntax.mk_leq (code_tm b, max_code_tm))]))
        | Union (h, t) =>
            apply deriv_chars (derivative_of (term_of r))
              [definition s r, of_set h, of_set t]
        | _ => raise ERR "derivative" "not a character set"
      fun of_chars intervals =
        let
          val inside = member intervals
          val condition =
            list_mk_disj (List.map (char_in_at chr) intervals)
        in
          proved (node s (if inside then Nil else Empty), fn () =>
            (* every character is in the full set *)
            if intervals = [(0, max_code)] then
              apply reglan_deriv_allchar raw [valid ()]
            else if inside then
              char_chosen (CONJ (of_set x) (holds condition))
            else
              char_rejected
                (CONJ (of_set x) (holds (mk_neg condition))))
        end
      fun of_shape () =
        case shape_of x of
          Empty => law (x, reglan_deriv_none)
        | Universal =>
            proved (x, fn () =>
              apply reglan_deriv_universal raw [valid ()])
        | Nil => law (node s Empty, reglan_deriv_to_re_nil)
        | Range interval => of_chars [interval]
        | Concat (h, t) =>
            let
              val dh = d h
              val left = concat s (#1 dh, t)
            in
              if nullable h then
                let
                  val dt = d t
                  val sum = union s (#1 left, #1 dt)
                in
                  after sum (fn () =>
                    trans
                      (apply deriv_concat_nullable raw
                         [definition s x, EQT_ELIM (nullable_thm h),
                          proof_of dh, proof_of dt])
                      (cong2 reglan_union_equiv (proof_of left)
                         (refl (term_of (#1 dt)))))
                end
              else
                after left (fn () =>
                  apply deriv_concat_strict raw
                    [definition s x, EQF_ELIM (nullable_thm h), proof_of dh])
            end
        | Union (y, z) => both (union s) deriv_union (y, z)
        | Inter (y, z) => both (inter s) deriv_inter (y, z)
        | Comp y =>
            let val p = d y
            in
              after (comp s (#1 p)) (fn () =>
                apply deriv_comp raw [definition s x, valid (), proof_of p])
            end
        | Star y =>
            let val p = d y
            in
              after (concat s (#1 p, x)) (fn () =>
                apply deriv_star raw [definition s x, proof_of p])
            end
        | Opaque _ =>
            let
              val head = node s (OpaqueDerivative (x, chr))
              val result = node s (Concat (head, node s Nil))
            in
              proved (result, fn () => into s result
                (trans (folding (definition s head))
                       (mp reglan_equiv_sym
                         (rewr reglan_equiv_concat_nil_right
                           (valOf (definition_of result))))))
            end
        | OpaqueDerivative _ => unsupported_derivative ()
        | Loop (y, i, n) =>
            let
              val m = Arbnum.less1 n
              val k =
                if is_number Arbnum.zero i then i else Arbnum.less1 i
              val p = d y
              val rest = loop s (y, k, m)
              val whole = concat s (#1 p, #1 rest)
              val num = numSyntax.mk_numeral
            in
              after whole (fn () =>
                trans
                  (apply deriv_loop raw
                     [definition s x,
                      ground_prove
                        (mk_eq (num n, numSyntax.mk_suc (num m))),
                      ground_prove
                        (mk_eq
                           (numSyntax.mk_minus
                              (num i, numSyntax.term_of_int 1),
                            num k)),
                      proof_of p])
                  (cong2 reglan_concat_equiv (refl (term_of (#1 p)))
                     (proof_of rest)))
            end
    in
      case chars_of x of
        SOME intervals => of_chars intervals
      | NONE => of_shape ()
    end

  (* Reverse the normal-form graph for a suffix, leaving the input graph
     and all intermediate expressions shared. *)
  local
    val equations = List.map (equal_equiv o SPEC_ALL)
      (CONJUNCTS (SPEC_ALL reglan_reverse_def))
    fun head law = fst (strip_comb (rand (equiv_lhs (concl law))))
    val laws = List.map (fn th => (head th, th)) equations
    val named =
      List.map (fn (operator, th) => (operator, by_definitions th))
        (List.filter (fn (operator, _) => List.exists (same_const operator)
          [concat_tm, union_tm, inter_tm, comp_tm, star_tm, loop_tm]) laws)
    fun law (choices : (term * thm) list) operator = #2
      (valOf (List.find (same_const operator o #1) choices))
  in
    fun reverse (s : session) r =
      memo (#reversals s) (id_of r) (fn () =>
        let
          val raw = mk_comb (reverse_tm, term_of r)
          fun atom () = by_law s
            (r, law laws (fst (strip_comb (term_of r))), raw)
          fun opaque_reverse () =
            let val original = mk_comb (reverse_tm, opaque_original r) in
              unchanged s (opaque_node s original (SOME r))
            end
          fun through operator (result, proof) =
            proved (result, fn () =>
              trans (apply (law named operator) raw [definition s r])
                (proof ()))
          fun binary operator congruence build (x, y) =
            let
              val output =
                of_operands congruence build (reverse s x, reverse s y)
            in through operator (#1 output, fn () => proof_of output) end
          fun unary operator congruence build x =
            let
              val child = reverse s x
              val output = build (#1 child)
            in through operator (#1 output, fn () =>
              trans (mp congruence (proof_of child)) (proof_of output)) end
        in
          case shape_of r of
            Empty => atom ()
          | Universal => atom ()
          | Range _ => atom ()
          | Nil => by_law s (r, equal_equiv reglan_reverse_empty_word, raw)
          | Concat (x, y) =>
              binary concat_tm reglan_concat_equiv (concat s) (y, x)
          | Union pair => binary union_tm reglan_union_equiv (union s) pair
          | Inter pair => binary inter_tm reglan_inter_equiv (inter s) pair
          | Comp x => unary comp_tm reglan_comp_equiv (comp s) x
          | Star x => unary star_tm reglan_star_equiv (star s) x
          | Loop (x, i, n) =>
              let
                val child = reverse s x
                val output = loop s (#1 child, i, n)
                val lo = numSyntax.mk_numeral i
                val hi = numSyntax.mk_numeral n
                val reversed = list_mk_comb (loop_tm,
                  [mk_comb (reverse_tm, term_of x), lo, hi])
              in
                through loop_tm (#1 output, fn () =>
                  trans (apply reglan_loop_equiv reversed [proof_of child])
                    (proof_of output))
              end
          | Opaque (_, _, SOME operand) =>
              proved (operand, fn () =>
                let val unfolding = AP_TERM reverse_tm (definition s r) in
                  trans (equal_equiv unfolding)
                    (rewr reglan_reverse_involution (rhs (concl unfolding)))
                end)
          | Opaque (_, _, NONE) => opaque_reverse ()
          | OpaqueDerivative _ => opaque_reverse ()
        end)
  end

  fun convert (s : session) tm : normal =
    SmtPointerTable.memo (#converted s) tm (fn () =>
      let
        val (head, args) = strip_comb tm
        fun is c = same_const head c
        (* rewrite by a law and convert the result *)
        fun after step =
          let
            val next = convert s (rand (concl step))
          in
            proved (#1 next, fn () => trans step (proof_of next))
          end
        fun rewritten law = after (rewr law tm)
        (* an operator applied to the operands, given the congruence law and
           the normal form of the operator applied to their normal forms *)
        fun operator cong (built : normal) operands =
          let val link = later s (#2 built)
          in
            proved (#1 built, fn () =>
              trans (apply cong tm (List.map proof_of operands)) (link ()))
          end
        fun unary cong build r =
          let val a = convert s r
          in operator cong (build (#1 a)) [a] end
        fun binary cong build (r, t) =
          let
            val a = convert s r
            val b = convert s t
          in
            operator cong (build (#1 a, #1 b)) [a, b]
          end
      in
        case args of
          [] =>
            if is none_tm then unchanged s (node s Empty)
            else if is all_tm then unchanged s (node s Universal)
            else if is allchar_tm then
              unchanged s (node s (Range (0, max_code)))
            else opaque s tm
        | [a] =>
            if is reverse_tm then
              unary reglan_reverse_equiv (reverse s) a
            else if is to_re_tm andalso
              same_const (fst (strip_comb a)) string_concat_tm
            then rewritten reglan_equiv_to_re_concat
            else if is to_re_tm then
              (memo (#leaves s) tm (fn () =>
                let
                  val (codes, rep) = literal a
                  val (r, proof) = word s (a, codes, rep)
                  val link = later s proof
                in
                  proved (r, link)
                end)
               handle HOL_ERR _ => opaque s tm)
            else if is comp_tm then unary reglan_comp_equiv (comp s) a
            else if is star_tm then unary reglan_star_equiv (star s) a
            else if is plus_tm then rewritten reglan_equiv_plus
            else if is opt_tm then rewritten reglan_equiv_opt
            else opaque s tm
        | [a, b] =>
            if is range_tm then
              (memo (#leaves s) tm (fn () => range_of_strings s (tm, a, b))
               handle HOL_ERR _ => opaque s tm)
            else if is concat_tm then
              binary reglan_concat_equiv (concat s) (a, b)
            else if is union_tm then
              binary reglan_union_equiv (union s) (a, b)
            else if is inter_tm then
              binary reglan_inter_equiv (inter s) (a, b)
            else if is diff_tm then rewritten reglan_equiv_diff
            else if is power_tm then rewritten reglan_equiv_power_loop
            else if is deriv_tm then
              let
                val evaluated = control a
                val code = rhs (concl evaluated)
              in
                if not (aconv a code) then
                  after (equal_equiv
                    (MK_COMB (AP_TERM deriv_tm evaluated, REFL b)))
                else
                  case Lib.total numSyntax.dest_numeral code of
                    NONE => opaque s tm
                  | SOME n =>
                      if Arbnum.compare (n, Arbnum.fromInt max_code) = GREATER
                      then
                        proved (node s Empty, fn () =>
                          apply reglan_deriv_beyond tm [ground_prove
                            (numSyntax.mk_less (max_code_tm, code))])
                      else
                        unary reglan_equiv_deriv
                          (deriv s (given_character (Arbnum.toInt n))) b
              end
            else opaque s tm
        | [r, i, n] =>
            if is loop_tm then
              let
                val lo = control i
                val hi = control n
                val i' = rhs (concl lo)
                val n' = rhs (concl hi)
              in
                if not (aconv i i' andalso aconv n n') then
                  after (equal_equiv
                    (MK_COMB (AP_TERM (mk_comb (loop_tm, r)) lo, hi)))
                else
                  case (Lib.total numSyntax.dest_numeral i',
                        Lib.total numSyntax.dest_numeral n') of
                    (SOME low, SOME high) =>
                      unary reglan_loop_equiv
                        (fn x => loop s (x, low, high)) r
                  | _ => opaque s tm
              end
            else opaque s tm
        | _ => opaque s tm
      end)

  (* -------------------------------------------------------------------- *)
  (* Character classes                                                    *)
  (* -------------------------------------------------------------------- *)

  type char_class =
    {member : interval list -> bool,
     intervals : interval list}        (* sorted *)

  (* The coarsest partition of 0..max_code by which of the sets in ranges
     contain a code point. *)
  fun partition (ranges : interval list list) : char_class list =
    let
      val starts =
        Lib.sort (Lib.curry (op <=))
          (Lib.mk_set
             (0 :: List.concat
                     (List.map (fn (a, b) =>
                        if b < max_code then [a, b + 1] else [a])
                        (List.concat ranges))))
      fun elementary (lo :: (rest as next :: _)) =
            (lo, next - 1) :: elementary rest
        | elementary [lo] = [(lo, max_code)]
        | elementary [] = []
      fun membership (lo, _) = List.map (List.exists (covers lo)) ranges
      val compare_membership = Lib.list_compare Lib.bool_compare
      val classes =
        List.foldr (fn (interval, classes) =>
          let
            val key = membership interval
            val others =
              Option.getOpt (Redblackmap.peek (classes, key), [])
          in Redblackmap.insert (classes, key, interval :: others) end)
          (Redblackmap.mkDict compare_membership) (elementary starts)
      fun class (bits, intervals) =
        let val table = ListPair.zip (ranges, bits)
        in
          {member = fn set => Lib.assoc set table, intervals = intervals}
        end
    in
      List.map class (Redblackmap.listItems classes)
    end

  (* -------------------------------------------------------------------- *)
  (* Exploration                                                          *)
  (* -------------------------------------------------------------------- *)

  datatype relation = Equivalence | Inclusion

  datatype context =
      Pair of re * re
    | Append of (re * re) * re * context
    | Join of (re * re) * context * context

  (* A pair of normal forms with its successor for each character class. *)
  type explored =
    {pair : re * re,
     successors : (char_class * normal * normal * context) list}

  fun pair_key (x, y) : key = ([id_of x, id_of y], [])

  (* Pairs that are related whatever their derivatives are; the closure
     theorems do not ask for them to be in the relation. *)
  fun trivial relation (x, y) =
    same x y orelse
    (relation = Inclusion andalso (is_empty x orelse is_universal y))

  (* After matching the groups of summands, only their tails enter the
     relation. An opaque derivative anywhere else cannot be explored. *)
  fun context relation (pair as (x, y)) =
    if trivial relation pair orelse
       not (has_opaque_derivative x orelse has_opaque_derivative y)
    then Pair pair
    else
      case (shape_of x, shape_of y) of
        (Concat (h, t), Concat (k, u)) =>
          if same h k andalso is_opaque_derivative h then
            Append (pair, h, context relation (t, u))
          else unsupported_derivative ()
      | (Union (a, b), Union (u, v)) =>
          Join (pair, context relation (a, u), context relation (b, v))
      | _ => unsupported_derivative ()

  fun context_pairs context rest =
    case context of
      Pair pair => pair :: rest
    | Append (_, _, tail) => context_pairs tail rest
    | Join (_, left, right) => context_pairs left (context_pairs right rest)

  fun agree Equivalence (x, y) = nullable x = nullable y
    | agree Inclusion (x, y) = not (nullable x) orelse nullable y

  (* A word on one line, as a concatenation of SMT-LIB literals in which a
     long run of one character is written once, with its length. *)
  fun show_word codes =
    let
      fun literal codes =
        "\"" ^ SmtLib_String_Literal.encode_string_literal codes ^ "\""
      fun run c (d :: rest, n) =
            if c = d then run c (rest, n + 1) else (n, d :: rest)
        | run _ ([], n) = (n, [])
      fun plain ([], parts) = parts
        | plain (short, parts) = literal (List.rev short) :: parts
      fun scan ([], short, parts) = List.rev (plain (short, parts))
        | scan (c :: rest, short, parts) =
            let val (n, rest) = run c (rest, 1)
            in
              if n <= 3 then
                scan (rest, List.tabulate (n, fn _ => c) @ short, parts)
              else
                scan (rest, [],
                      (literal [c] ^ " (" ^ Int.toString n ^ " times)") ::
                      plain (short, parts))
            end
    in
      if List.null codes then literal []
      else String.concatWith " ^ " (scan (codes, [], []))
    end

  fun separating relation (x, _) word =
    let
      val side =
        case relation of
          Inclusion => "in the first language but not in the second"
        | Equivalence =>
            if nullable x then "in the first language only"
            else "in the second language only"
    in
      ERR "explore"
        ("the separating word " ^ show_word word ^ " is " ^ side)
    end

  (* All pairs that derivatives reach from the start pair, breadth first, so
     that a separating word is a shortest one. *)
  fun explore s relation start : explored list =
    let
      fun check (pair, word) =
        if agree relation pair then ()
        else if Redblackmap.numItems (!(#opaque s)) = 0 then
          raise separating relation pair (List.rev word)
        else raise ERR "explore"
          "the symbolic derivative relation does not close"
      fun visit ((successor, word), (queue, seen)) =
        if trivial relation successor orelse
           Redblackset.member (seen, pair_key successor)
        then (queue, seen)
        else
          (check (successor, word);
           ((successor, word) :: queue,
            Redblackset.add (seen, pair_key successor)))
      fun walk ([], [], _, explored) = List.rev explored
        | walk ([], back, seen, explored) =
            walk (List.rev back, [], seen, explored)
        | walk ((pair as (x, y), word) :: front, back, seen, explored) =
            let
              val classes =
                partition (merge_ranges (ranges_of x, ranges_of y))
              val successors =
                List.map (fn class : char_class =>
                  let
                    val c = any_character s (#member class)
                    val (dx, dy) = (deriv s c x, deriv s c y)
                  in (class, dx, dy, context relation (#1 dx, #1 dy)) end)
                  classes
              val (back, seen) =
                List.foldl (fn ((class : char_class, _, _, ctx), found) =>
                  let val next_word = #1 (hd (#intervals class)) :: word
                  in
                    List.foldl (fn (pair, found) =>
                      visit ((pair, next_word), found)) found
                      (context_pairs ctx [])
                  end) (back, seen) successors
            in
              walk (front, back, seen,
                    {pair = pair, successors = successors} :: explored)
            end
      val (queue, seen) =
        visit ((start, []), ([], Redblackset.empty key_compare))
    in
      walk (queue, [], seen, [])
    end

  (* -------------------------------------------------------------------- *)
  (* The proof of an explored relation                                    *)
  (* -------------------------------------------------------------------- *)

  val relation_var =
    genvar (list_mk_fun ([reglan_ty, reglan_ty], bool))

  (* The theorem that closes a relation, the property it asks of each pair and
     the definition of that property. *)
  fun closure_theorem Equivalence =
        (reglan_bisim, bisim_step_tm, reglan_bisim_step_def)
    | closure_theorem Inclusion =
        (reglan_sim, sim_step_tm, reglan_sim_step_def)

  (* |- the pair (x, y) is trivial or in the relation, where members are the
     facts R x y of the explored pairs *)
  fun successor_related relation members (x, y) =
    let
      val (a, b) = (term_of x, term_of y)
      val in_relation = list_mk_comb (relation_var, [a, b])
      val others =
        (case relation of
           Equivalence => []
         | Inclusion => [mk_eq (a, none_tm), mk_eq (b, all_tm)]) @
        [in_relation]
    in
      one_of (mk_eq (a, b), others)
        (if same x y then REFL a
         else if not (trivial relation (x, y)) then
           Redblackmap.find (members, pair_key (x, y))
         else if is_empty x then REFL a
         else REFL b)
    end

  val [context_base, context_append, context_join] =
    CONJUNCTS reglan_context_rules

  fun successor_context s relation members =
    let
      val (a, b) = (genvar reglan_ty, genvar reglan_ty)
      val test = list_mk_comb (relation_var, [a, b])
      val eq = mk_eq (a, b)
      val body = case relation of
        Equivalence => mk_disj (eq, test)
      | Inclusion => list_mk_disj
          [eq, mk_eq (a, none_tm), mk_eq (b, all_tm), test]
      val base = list_mk_abs ([a, b], body)
      fun fold (x, y) = CONV_RULE
        (RATOR_CONV (RAND_CONV (K (SYM (definition s x)))) THENC
         RAND_CONV (K (SYM (definition s y))))
      fun close (Pair (x, y)) =
            MP (BETA_RULE (SPECL [base, term_of x, term_of y] context_base))
               (successor_related relation members (x, y))
        | close (Append (pair, h, tail)) =
            let
              val th = close tail
              val args = snd (strip_comb (concl th))
              val rule = SPECL (base :: term_of h :: tl args) context_append
            in fold pair (MP rule th) end
        | close (Join (pair, left, right)) =
            fold pair (mp context_join (CONJ (close left) (close right)))
    in close end

  fun discharge_class (s : session) code ranges ((lo, hi), member, th) =
    let
      val char_in = char_in_at code
      fun char_set intervals = list_mk_disj (List.map char_in intervals)
      val inside = char_in (lo, hi)
      fun fact (tag, bounds) prove =
        memo (#facts s) (tag :: lo :: hi :: bounds, []) prove
      val valid =
        fact (0, []) (fn () =>
          mp
            (mp reglan_char_in_valid
               (ground_prove
                  (numSyntax.mk_leq (code_tm hi, max_code_tm))))
            (ASSUME inside))
      (* |- c is in the set, or |- it is not *)
      fun membership set =
        fact (1, List.concat (List.map (fn (a, b) => [a, b]) set))
          (fn () =>
             if member set then
               let
                 val (a, b) = valOf (List.find (covers lo) set)
                 val within =
                   mp
                     (mp reglan_char_in_within
                        (ground_prove
                           (mk_conj
                              (numSyntax.mk_leq (code_tm a, code_tm lo),
                               numSyntax.mk_leq (code_tm hi,
                                                 code_tm b)))))
                     (ASSUME inside)
               in
                 one_of (char_in (hd set), List.map char_in (tl set))
                   within
               end
             else
               let
                 fun outside (a, b) =
                   mp
                     (mp reglan_char_in_outside
                        (ground_prove
                           (mk_disj
                              (numSyntax.mk_less (code_tm hi, code_tm a),
                               numSyntax.mk_less (code_tm b,
                                                  code_tm lo)))))
                     (ASSUME inside)
                 fun none_of (interval, []) = outside interval
                   | none_of (interval, next :: rest) =
                       EQ_MP
                         (SYM (CONJUNCT2
                            (SPECL [char_in interval,
                                    char_set (next :: rest)]
                               boolTheory.DE_MORGAN_THM)))
                         (CONJ (outside interval) (none_of (next, rest)))
               in
                 none_of (hd set, tl set)
               end)
    in
      List.foldl (fn (r, th) => PROVE_HYP (membership r) th)
        (PROVE_HYP valid th) ranges
    end

  fun split_intervals code cases beyond =
    let
      fun split _ [] = raise ERR "split_intervals" "no interval"
        | split above [(_, last)] =
            DISJ_CASES (mp reglan_char_in_split_last above)
              last beyond
        | split above (((lo, hi), first) :: rest) =
            let
              val next = code_tm (hi + 1)
              val cut =
                mp
                  (mp reglan_char_in_split
                     (ground_prove
                        (mk_eq (numSyntax.mk_plus
                                  (code_tm hi, numSyntax.term_of_int 1),
                                next))))
                  above
              val later = ASSUME (numSyntax.mk_leq (next, code))
            in
              DISJ_CASES cut first (split later rest)
            end
    in
      split (SPEC code arithmeticTheory.ZERO_LESS_EQ) cases
    end

  (* |- ?a' b'. (a', b') is trivial or in the relation /\ derivative
     equivalences, from the successor (x, y), given for each side
     |- reglan_equiv (re_deriv c t) (term_of successor) *)
  fun witness certify goal ctx (x, x_th) (y, y_th) =
    let
      val (a', inner) = dest_exists goal
      val inner = subst [a' |-> term_of x] inner
    in
      EXISTS (goal, term_of x)
        (EXISTS (inner, term_of y)
           (LIST_CONJ [certify ctx, x_th, y_th]))
    end

  (* |- ?a' b'. ...: the goal for the character char_var, one proof for each
     class, under the memberships that define it, and a case split along its
     intervals. *)
  fun successor_step s relation members goal
                     ({pair = (x, y), successors} : explored) =
    let
      val ranges = merge_ranges (ranges_of x, ranges_of y)
      val char_var = #character s
      val certify = successor_context s relation members
      fun class_theorem ({member, intervals}, dx : normal, dy : normal, ctx) =
        let
          val th =
            witness certify goal ctx (#1 dx, proof_of dx)
              (#1 dy, proof_of dy)
        in
          List.map (fn interval => (interval, member, th)) intervals
        end
      val cases =
        Lib.sort (fn (i, _, _) => fn (j, _, _) =>
                    interval_compare (i, j) <> GREATER)
          (List.concat (List.map class_theorem successors))
      (* discharge the memberships for a character of one interval *)
      val beyond =
        let
          val outside = ASSUME (numSyntax.mk_less (max_code_tm, char_var))
          val empty = node s Empty
          fun step z =
            apply reglan_deriv_beyond
              (list_mk_comb (deriv_tm, [char_var, term_of z])) [outside]
        in
          witness certify goal (Pair (empty, empty))
            (empty, step x) (empty, step y)
        end
    in
      split_intervals char_var
        (List.map (fn (interval, member, th) =>
           let val proof = discharge_class s char_var ranges
             (interval, member, th)
           in (interval, proof) end) cases) beyond
    end

  (* |- the step property of the pair, at the character char_var *)
  fun pair_step s relation members
                (explored as {pair = (x, y), ...} : explored) =
    let
      val (_, _, definition) = closure_theorem relation
      val char_var = #character s
      val unfolded =
        SPECL [relation_var, char_var, term_of x, term_of y] definition
      val (empty_word, successor) = dest_conj (rhs (concl unfolded))
      val x_th = nullable_thm x
      val y_th = nullable_thm y
      val first =
        case relation of
          Equivalence => TRANS x_th (SYM y_th)
        | Inclusion =>
            let val (p, q) = dest_imp empty_word
            in
              if nullable x then DISCH p (EQT_ELIM y_th)
              else DISCH p (CONTR q (EQ_MP x_th (ASSUME p)))
            end
      val th =
        CONJ first (successor_step s relation members successor explored)
    in
      EQ_MP (SYM unfolded) th
    end

  (* A balanced tree of pairs, so that membership takes logarithmically many
     steps. *)
  datatype tree =
      Leaf of explored * term
    | Node of tree * tree * term

  fun tree_tm (Leaf (_, tm)) = tm
    | tree_tm (Node (_, _, tm)) = tm

  fun tree explored =
    balanced
      (fn e as {pair = (x, y), ...} : explored =>
         Leaf (e, list_mk_comb (rel_pair_tm, [term_of x, term_of y])))
      (fn (l, r) =>
         Node (l, r, list_mk_comb (rel_union_tm, [tree_tm l, tree_tm r])))
      explored

  (* |- reglan_closed property tree, from the steps of its pairs *)
  fun closed_tree step (Leaf (e, _)) = mp reglan_closed_pair (step e)
    | closed_tree step (Node (l, r, _)) =
        mp reglan_closed_union
          (CONJ (closed_tree step l) (closed_tree step r))

  (* |- R a b for every pair of the tree *)
  fun memberships root =
    let
      (* Instantiating all variables at once keeps the subtrees shared:
         specialising them in turn would copy those specialised earlier. *)
      fun instance law =
        let
          val (vars, _) = strip_forall (concl law)
          val law = SPECL vars law
        in
          fn terms => INST (ListPair.map (op |->) (vars, terms)) law
        end
      val pair_member = instance reglan_rel_pair_member
      val union_left = instance reglan_rel_union_left
      val union_right = instance reglan_rel_union_right
      (* up takes |- t a b, for the subtree t, to |- root a b *)
      fun walk (Leaf ({pair = (x, y), ...}, _), up, found) =
            up (pair_member [term_of x, term_of y]) :: found
        | walk (Node (l, r, _), up, found) =
            let
              fun into law th =
                let
                  val (rel, b) = dest_comb (concl th)
                  val a = rand rel
                in
                  up (MP (law [tree_tm l, tree_tm r, a, b]) th)
                end
            in
              walk (l, into union_left, walk (r, into union_right, found))
            end
    in
      walk (root, fn th => th, [])
    end

  (* Explore the pairs reachable from the start pair, then apply the closure
     theorem to the relation made of them: the theorem of the decision, in
     the normal forms of the start pair. *)
  fun relate s relation (start as (x0, y0)) =
    let
      val explored = explore s relation start
      val char_var = #character s
      val _ = if null explored then () else ignore (node s Empty)
      val (law, step_tm, _) = closure_theorem relation
      (* The relation stays a variable until the end, and each of its pairs
         is a conjunct of one hypothesis. *)
      val members =
        case explored of
          [] => []
        | _ =>
            assumed
              (List.map (fn {pair = (x, y), ...} : explored =>
                 (pair_key (x, y),
                  list_mk_comb (relation_var, [term_of x, term_of y])))
                 explored)
      val table =
        List.foldl (fn ((key, th), table) =>
          Redblackmap.insert (table, key, th))
          (Redblackmap.mkDict key_compare) members
      val property = list_mk_comb (step_tm, [relation_var, char_var])
      val root =
        case explored of [] => NONE | _ => SOME (tree explored)
      val closed =
        case root of
          NONE => SPEC property reglan_closed_none
        | SOME t =>
            closed_tree (pair_step s relation table) t
      (* quantifying and instantiating traverse the hypotheses, so each is
         done once, for all pairs together *)
      val relation_tm =
        case root of NONE => rel_none_tm | SOME t => tree_tm t
      fun seal closure =
        let
          val both = INST [relation_var |-> relation_tm]
            (CONJ closure (successor_related relation table start))
        in
          case root of
            NONE => both
          | SOME t => discharge (memberships t) both
        end
      fun finish premise start_fact =
        MP (SPECL [term_of x0, term_of y0]
          (MP (SPEC relation_tm law) premise)) start_fact
      (* Only the definitions mentioning the character prevent GEN.
         The relation and the start pair stay named when they are
         specialized, so their independent subgraphs stay shared. *)
      val (dependent, _) = compound_groups s
      val premise = GEN char_var
        (if null dependent then closed
         else restore_compounds [] dependent closed)
      val (premise, start_fact) = CONJ_PAIR (seal premise)
    in
      later s (Susp.delay (fn () => finish premise start_fact))
    end

  (* -------------------------------------------------------------------- *)
  (* Entry points                                                         *)
  (* -------------------------------------------------------------------- *)

  (* All case branches use the same graph for opaque operands. Restore
     hypotheses with these representatives so kernel comparisons between
     distinct guards can stop at equal shared arguments. The graph
     retains abstractions in their original scopes. *)
  fun new_opaque_sharing () =
    let
      open SmtReplayGraph
      val graph = new ()
      val scope = root_scope graph
      val seen = SmtReplayCanon.new_pointer_table ()
      fun visit tm = SmtPointerTable.memo seen tm (fn () =>
        if is_comb tm then
          application graph scope (visit (rator tm), visit (rand tm))
        else if is_var tm then resolve_variable graph scope tm
        else if is_const tm then constant graph scope tm
        else #node (retain_source graph scope tm))
    in representative graph o visit end

  (* Query the empty word only when a derivative needs to distinguish it.
     The same assignment is used throughout one exploration. *)
  fun with_nullability_align align run input =
    let
      val empty = Redblackmap.mkDict (SmtReplayTermBridge.new_term_order ())
      fun prove share assumptions =
        run (new_session share assumptions) input
        handle Split_nullable r => split share assumptions r
      and split share assumptions original =
        let
          val r = share original
          fun branch value = prove share (Redblackmap.insert
            (assumptions, r, (r, value)))
          val positive = branch true
          val negative = branch false
          val test = mk_comb (nullable_tm, r)
          val negative =
            align (concl positive) negative
            handle HOL_ERR _ => raise ERR "with_nullability"
              "membership depends on nullability"
        in
          DISJ_CASES (SPEC test boolTheory.EXCLUDED_MIDDLE) positive negative
        end
    in
      run (new_session I empty) input
      handle Split_nullable r => split (new_opaque_sharing ()) empty r
    end

  fun with_nullability run =
    with_nullability_align SmtReplayTermBridge.align_conclusion run

  fun derivative_equiv s (r, t) =
    let
      val x = convert s r
      val y = convert s t
      val related = relate s Equivalence (#1 x, #1 y)
      val () = conclude s
    in
      trans (proof_of x)
        (trans (related ()) (mp reglan_equiv_sym (proof_of y)))
    end

  val right_var_of_subset = mk_var ("s", reglan_ty)

  fun transport_subset (r, t) (left, right) inclusion =
    let
      val law = INST
        [expression_var |-> r, left_lang_var |-> rand (concl left),
         right_var_of_subset |-> t, right_lang_var |-> rand (concl right)]
        reglan_equiv_subset
    in
      MP law (LIST_CONJ [left, right, inclusion])
    end

  fun derivative_subset s (r, t) =
    let
      val x = convert s r
      val y = convert s t
      val related = relate s Inclusion (#1 x, #1 y)
      val () = conclude s
    in
      transport_subset (r, t) (proof_of x, proof_of y) (related ())
    end

  (* Both inclusion branches specialize the same quantified law with the
     original endpoint objects. Alpha conversion checks the binder and
     reaches those shared objects without opening them. *)
  fun derivative_subset_with_guards pair =
    let
      fun align target theorem =
        EQ_MP (ALPHA (concl theorem) target) theorem
    in
      with_nullability_align align derivative_subset pair
    end

  (* Each Boolean node has one name.  The SAT goal contains only equations
     between names and implications from the opaque atoms to wellformedness. *)
  local
    val definitions = List.map SPEC_ALL (CONJUNCTS (SPEC_ALL re_lang_def))
    val wf = SPEC_ALL re_lang_wf
    val wf_regex = rand (rator (lhand (concl wf)))
    val wf_word = rand (lhand (concl wf))
    fun op_of law = fst (strip_comb (rand (rator (lhs (concl law)))))
    val boolean_heads = [none_tm, all_tm, union_tm, inter_tm, diff_tm, comp_tm]
    val boolean_laws =
      List.filter (fn law =>
        List.exists (same_const (op_of law)) boolean_heads) definitions
    val all_word = REWR_CONV
      (List.find (same_const all_tm o op_of) boolean_laws |> valOf)
    fun applicable r =
      List.exists (same_const (fst (strip_comb r))) boolean_heads

    val equiv_by_languages = SYM (SPEC_ALL reglan_equiv_def)
    val (left_var, right_var) =
      let val rhs = rhs (concl equiv_by_languages)
      in (rand (rator rhs), rand rhs) end

    fun prove relation (r, t) =
      let
        val u = genvar (type_of word_var)
        val valid = genvar bool
        val actual_valid = rhs (concl (all_word (membership all_tm u)))
        val nodes = ref
          (Redblackmap.mkDict (SmtReplayTermBridge.new_term_order ()))
        val definitions = ref []
        val clauses = ref []
        val names = ref [valid |-> actual_valid]
        val expressions = ref []
        fun name e = memo nodes e (fn () =>
          let
            val v = genvar reglan_ty
            val p = genvar bool
            val target = membership v u
            val (head, args) = strip_comb e
            val (clause, fact) =
              case List.find (fn law => same_const (op_of law) head)
                     boolean_laws of
                SOME law =>
                  let
                    val (operands, children) = ListPair.unzip
                      (List.map name args)
                    val definition = list_mk_comb (head, operands)
                    val body =
                      case children of
                        [a,b] => if same_const head union_tm then mk_disj (a,b)
                                 else if same_const head inter_tm then
                                   mk_conj (a,b)
                                 else mk_conj (a, mk_neg b)
                      | [a] => mk_conj (valid, mk_neg a)
                      | _ => if same_const head all_tm then valid else F
                    fun fact lookup =
                      TRANS (AP_THM (AP_TERM lang_tm (lookup v)) u)
                        (REWR_CONV law (membership definition u))
                  in
                    definitions := (v, mk_eq (v, definition)) :: !definitions;
                    (mk_eq (p, body), fact)
                  end
              | NONE => (mk_imp (p, valid), fn _ =>
                         INST [wf_regex |-> v, wf_word |-> u] wf)
          in
            expressions := (v |-> e) :: !expressions;
            names := (p |-> target) :: !names;
            clauses := (clause, fact) :: !clauses;
            (v, p)
          end)
        val (left, p) = name r
        val (right, q) = name t
        val goal = case relation of
          Equivalence => mk_eq (p, q)
        | Inclusion => mk_imp (p, q)
        val conditions = balanced #1 mk_conj (!clauses)
        val theorem =
          SmtSkeletonProve.propositional_prove (mk_imp (conditions, goal))
        val proofs = case !definitions of
          [] => Redblackmap.mkDict Term.compare
        | defs =>
            List.foldl (fn ((v, th), table) =>
              Redblackmap.insert (table, v, th))
              (Redblackmap.mkDict Term.compare)
              (assumed defs)
        fun lookup v = Redblackmap.find (proofs, v)
        val generic = GEN u (MP (INST (!names) theorem)
          (conjoined (List.map (fn (_, fact) => fact lookup) (!clauses))))
        val generic = case relation of
          Equivalence => EQ_MP
            (INST [left_var |-> left, right_var |-> right] equiv_by_languages)
            generic
        | Inclusion => generic
        (* Generalize and apply the equivalence law before restoring the
           input graph. Discharge all constructor definitions together. *)
        val restore = subst (!expressions)
        val result = INST (!expressions) generic
        fun definition_instance (_, equation) =
          let val (a, b) = dest_eq (restore equation)
          in SmtReplayTermBridge.nodewise_equality a b end
        val result =
          case !definitions of
            [] => result
          | defs => discharge (List.map definition_instance defs) result
        val (left, right) = (restore left, restore right)
      in
        if Portable.pointer_eq (left, r) andalso
           Portable.pointer_eq (right, t) then result
        else
          case relation of
            Equivalence =>
              SmtReplayTermBridge.align_conclusion
                (list_mk_comb (equiv_tm, [r, t])) result
          | Inclusion =>
              transport_subset (r, t)
                (equal_equiv (SmtReplayTermBridge.nodewise_equality r left),
                 equal_equiv (SmtReplayTermBridge.nodewise_equality t right))
                result
      end
  in
    fun equiv_prove (pair as (r, t)) =
      if Portable.pointer_eq (r, t) then refl r
      else if applicable r orelse applicable t then
        (prove Equivalence pair
         handle HOL_ERR _ => with_nullability derivative_equiv pair)
      else with_nullability derivative_equiv pair

    fun subset_prove (pair as (r, t)) =
      if applicable r orelse applicable t then
        (prove Inclusion pair
         handle HOL_ERR _ => derivative_subset_with_guards pair)
      else derivative_subset_with_guards pair
  end

  (* One proof of a class derivative serves all intervals of the class. *)
  fun derivative_cases (code, regex) consume =
    let
      val derivative_congruence = SPEC_ALL reglan_equiv_deriv
      fun prove outer () =
        let
          val char_var = #character outer
          val start = convert outer regex
          val ranges = ranges_of (#1 start)
          fun in_class ({member, intervals} : char_class) =
            let
              val comparisons = ref
                (Redblackmap.mkDict (SmtReplayTermBridge.new_term_order ()))
              fun compare target = memo comparisons target (fn () =>
                let
                  val session = session_for char_var (#share_opaque outer)
                    (#assignments outer)
                  val source = convert session regex
                  val output = convert session target
                  val dx = deriv session (any_character session member)
                    (#1 source)
                  val related = relate session Equivalence
                    (#1 dx, #1 output)
                  val derivative = later session (#2 dx)
                  (* Introduce the actual character with the opaque inputs,
                     while the derivative theorem is still named. *)
                  val () = #parameters session :=
                    (char_var |-> code) :: !(#parameters session)
                  val () = conclude session
                  val c = mk_var ("c", numSyntax.num)
                  val lift = mp (INST [c |-> code] derivative_congruence)
                    (proof_of source)
                in
                  trans lift (trans (derivative ())
                    (trans (related ())
                      (mp reglan_equiv_sym (proof_of output))))
                end)
              fun finish interval =
                let
                  val inside = ASSUME (char_in_at code interval)
                  fun derivative target =
                    discharge_class outer code ranges
                      (interval, member, compare target)
                in (interval, consume inside derivative) end
            in
              List.map finish intervals
            end
          val cases = Lib.sort (fn (i, _) => fn (j, _) =>
              interval_compare (i, j) <> GREATER)
            (List.concat (List.map in_class (partition ranges)))
          val outside = ASSUME (numSyntax.mk_less (max_code_tm, code))
          fun beyond target =
            let
              val step = apply reglan_deriv_beyond
                (list_mk_comb (deriv_tm, [code, regex])) [outside]
            in
              trans step (equiv_prove (none_tm, target))
            end
        in
          split_intervals code cases (consume outside beyond)
        end
    in
      with_nullability prove ()
    end

  (* |- !c. facts about c ==> reglan_equiv (re_deriv c x) y, from the proof at
     char_var.  Quantifying traverses the hypothesis about the definitions;
     specialising does not. *)
  fun quantified char_var (derivative : normal) =
    let
      val th = proof_of derivative
      (* the definitions are an equation or a conjunction, the facts not *)
      val facts =
        List.filter (fn h => not (is_eq h orelse is_conj h)) (hyp th)
    in
      GEN char_var (List.foldl (fn (h, th) => DISCH h th) th facts)
    end

  (* |- reglan_equiv (re_deriv code x) y, from the quantified theorem *)
  fun at_code theorem code =
    let
      fun discharge th =
        if is_imp_only (concl th) then
          let val (fact, _) = dest_imp (concl th)
          in discharge (MP th (EQT_ELIM (given_conv fact))) end
        else th
    in
      discharge (SPEC (code_tm code) theorem)
    end

  (* The derivative proofs that read the codes from the expression start, one
     for each code, and the expression reached.  A state and class read by one
     character code are derived at that code.  For more codes, deriving for
     each would repeat the whole proof: it is made once at a variable and
     quantified, which traverses the definitions, and then specialised to
     each. *)
  fun derivatives s codes start =
    let
      (* An opaque derivative can depend on the exact character. *)
      val symbolic = Redblackmap.numItems (!(#opaque s)) <> 0
      (* The first derivative of each class and whether other codes use it. *)
      val classes = ref (Redblackmap.mkDict key_compare)
      fun step (code, (x, steps)) =
        let
          val member = List.exists (covers code)
          val class = (class_of member x,
            if symbolic then [Arbnum.fromInt code] else [])
          fun record entry =
            classes := Redblackmap.insert (!classes, class, entry)
          val d =
            case Redblackmap.peek (!classes, class) of
              NONE =>
                let val d = deriv s (given_character code) x
                in record (code, d, false); d end
            | SOME (first, d, several) =>
                (if several orelse code = first then ()
                 else record (first, d, true);
                 d)
        in
          (#1 d, (code, x, class) :: steps)
        end
      val (last, reversed) = List.foldl step (start, []) codes
      val theorems = ref (Redblackmap.mkDict key_compare)
      val instances = ref (Redblackmap.mkDict key_compare)
      fun proof (code, x, class as (names, _)) =
        let val (_, d : normal, several) = Redblackmap.find (!classes, class)
        in
          if not several then d
          else
            let
              val member = List.exists (covers code)
              (* derived here, so that all nodes exist before the first
                 proof *)
              val general =
                memo theorems class (fn () =>
                  Susp.delay
                    (let val g = deriv s (any_character s member) x
                     in fn () => quantified (#character s) g end))
            in
              memo instances (names, [Arbnum.fromInt code]) (fn () =>
                proved (#1 d, fn () =>
                  at_code (Susp.force general) code))
            end
        end
    in
      (last, List.map proof (List.rev reversed))
    end

  fun dest_member tm =
    case strip_comb tm of
      (head, [string, regex]) =>
        if same_const head in_re_tm then (string, regex)
        else raise ERR "dest_member" "not a membership"
    | _ => raise ERR "dest_member" "not a membership"

  (* Expose only the known end of a word. The unexamined middle can stay as
     a string representation or an append of representations. *)
  fun unexamined word = ([], word, REFL word)

  (* Only the exposed list spine is reduced. The remainder can contain
     shared regexes inside an opaque string expression. *)
  val append_nil = REWR_CONV (CONJUNCT1 listTheory.APPEND)
  val append_cons = REWR_CONV (CONJUNCT2 listTheory.APPEND)

  fun join_lists tm =
    let val (prefix, _) = listSyntax.dest_append tm in
      if listSyntax.is_nil prefix then append_nil tm
      else if listSyntax.is_cons prefix then
        (append_cons THENC RAND_CONV join_lists) tm
      else REFL tm
    end

  fun join_prefix opening (codes, tail, first) next =
    let
      val (more, rest, second) =
        if listSyntax.is_nil tail then next ()
        else unexamined (rand (rhs (concl opening)))
      val append = rator (rator (rhs (concl opening)))
      val equation = TRANS opening (MK_COMB (AP_TERM append first, second))
      val joined = CONV_RULE (RAND_CONV join_lists) equation
      val residual =
        if listSyntax.is_nil tail then rest
        else listSyntax.mk_append (tail, rest)
    in (codes @ more, residual, joined) end

  fun literal_prefix string =
    let
      val rep = mk_comb (rep_tm, string)
      fun literal_only () =
        let val (codes, equation) = literal string
        in (codes, listSyntax.mk_nil numSyntax.num, equation) end
        handle HOL_ERR _ => unexamined rep
    in
      case strip_comb string of
        (head, [left, right]) =>
          if same_const head string_concat_tm then
            join_prefix (REWR_CONV smtstr_rep_concat rep) (literal_prefix left)
              (fn () => literal_prefix right)
          else literal_only ()
      | (head, [_]) =>
          if same_const head string_rev_tm then
            (case Lib.total (REWR_CONV smtstr_rev_concat) string of
               NONE => literal_only ()
             | SOME opening =>
                 let
                   val (codes, rest, fact) =
                     literal_prefix (rhs (concl opening))
                 in (codes, rest, TRANS (AP_TERM rep_tm opening) fact) end)
          else literal_only ()
      | _ => literal_only ()
    end

  fun literal_suffix remaining =
    let
      val reversed = listSyntax.mk_reverse remaining
    in
      if listSyntax.is_append remaining then
        let val (left,right) = listSyntax.dest_append remaining in
          join_prefix (REWR_CONV listTheory.REVERSE_APPEND reversed)
            (literal_suffix right) (fn () => literal_suffix left)
        end
      else
        case strip_comb remaining of
          (head, [string]) =>
            if same_const head rep_tm then
              let
                val reverse = mk_comb (string_rev_tm, string)
                val (codes, rest, fact) = literal_prefix reverse
                val opening =
                  REWR_CONV smtstr_rep_rev (mk_comb (rep_tm, reverse))
              in (codes, rest, TRANS (SYM opening) fact) end
            else unexamined reversed
        | _ => unexamined reversed
    end

  fun read_word steps initial =
    let
      val law = SPEC_ALL reglan_lang_step
      val (assumption, _) = dest_imp (concl law)
      val u = rand (rand (rand (concl law)))
      fun read (derivative : normal, th) =
        let
          val step = proof_of derivative
          val rest = rand (rand (rhs (concl th)))
          val (theta, _) = match_term assumption (concl step)
        in
          TRANS th (MP (INST ((u |-> rest) :: theta) law) step)
        end
    in
      List.foldl read initial steps
    end

  val empty_word_law = SYM (SPEC_ALL re_nullable_lang)

  fun decide_at s r rest =
    let
      val target = membership (term_of r) rest
      fun unfold () = PURE_ONCE_REWRITE_CONV [re_lang_def] target
    in
      if listSyntax.is_nil rest then
        SOME (later s (Susp.delay (fn () =>
          TRANS (INST [expression_var |-> term_of r] empty_word_law)
            (nullable_thm r))))
      else if is_empty r then SOME unfold
      else if is_universal r then
        SOME (fn () =>
          let
            val opening = unfold ()
            val proof = EQT_ELIM (simpLib.SIMP_CONV (bossLib.srw_ss ()) []
              (rhs (concl opening)))
          in TRANS opening (EQT_INTRO proof) end)
      else NONE
    end

  (* Keep the unknown word out of INST until the normal forms are restored.
     The exposed characters can still be read with the ordinary step law. *)
  fun read_known_end (s : session) codes rest start =
    let
      val tail =
        if listSyntax.is_nil rest then rest
        else
          let val name = genvar (type_of rest)
          in #parameters s := (name |-> rest) :: !(#parameters s); name end
      val word =
        List.foldr (fn (code, tail) => listSyntax.mk_cons (code_tm code, tail))
          tail codes
      val (last, steps) = derivatives s codes start
      val proof = later s (Susp.delay (fn () =>
        read_word steps (REFL (membership (term_of start) word))))
    in (last, proof) end

  fun compose_membership first next =
    TRANS first (SmtReplayTermBridge.exact_left (rhs (concl first)) next)

  (* A right derivative is a left derivative of the reversed residual.
     Both ends are consumed in the same normalization session. *)
  fun read_suffix s r rest (codes, middle, word) =
    let
      val reversal = reverse s r
      val rev_proof = later s (#2 reversal)
      val (last, reading) = read_known_end s codes middle (#1 reversal)
      val law = SPEC_ALL reglan_lang_reverse_step
    in
      (last, fn () =>
        let
          val rev_th = rev_proof ()
          val theta = #1 (match_term (lhand (concl law)) (concl rev_th))
          val exchange = MP (INST ((word_var |-> rest) :: theta) law) rev_th
          val predicate = rator (rhs (concl exchange))
          val exposed = TRANS exchange (AP_TERM predicate word)
        in
          compose_membership exposed (reading ())
        end)
    end

  val same_language = SPEC_ALL reglan_equiv_lang

  fun language_at proof word =
    let val theta = #1 (match_term (lhand (concl same_language)) (concl proof))
    in MP (INST ((word_var |-> word) :: theta) same_language) proof end

  fun read_prefix s tm regex (codes, rest, rep) =
    let
      val word = rhs (concl rep)
      val start = convert s regex
      val (last, reading) = read_known_end s codes rest (#1 start)
      fun prove () =
        let
          val opening = TRANS (REWR_CONV smt_in_re_rep tm)
                                (AP_TERM (mk_comb (lang_tm, regex)) rep)
          val normalized = TRANS opening (language_at (proof_of start) word)
        in
          compose_membership normalized (reading ())
        end
    in
      (last, rest, prove)
    end

  fun undecided_membership _ _ _ =
    raise ERR "member_conv" "membership depends on a nonliteral word"

  fun member_with undecided s tm =
    let
      val (string, regex) = dest_member tm
      val (last, rest, prefix) = read_prefix s tm regex (literal_prefix string)
      val decide = case decide_at s last rest of
        SOME decision => decision
      | NONE =>
          let
            val suffix as (codes, middle, _) = literal_suffix rest
          in
            if null codes then undecided s last rest
            else
              let
                val (final, exchange) = read_suffix s last rest suffix
                val proof =
                  case decide_at s final middle of
                    SOME decision => decision
                  | NONE => undecided s final middle
              in fn () => compose_membership (exchange ()) (proof ()) end
          end
      val () = conclude s
    in compose_membership (prefix ()) (decide ()) end

  val member_conv = with_nullability (member_with undecided_membership)

  (* Consuming a literal end can leave a residual that is empty by
     language equivalence even when its normal form is not re.none. *)
  fun empty_residual s r word =
    let
      val empty = convert s none_tm
      val proof = relate s Equivalence (r, #1 empty)
    in fn () =>
      let val equality = language_at (proof ()) word in
        TRANS equality (PURE_ONCE_REWRITE_CONV [re_lang_def]
          (rhs (concl equality)))
      end
    end

  val empty_residual_conv = with_nullability (member_with empty_residual)

  val intersection_at =
    let
      val sample = membership
        (list_mk_comb (inter_tm, [left_lang_var, right_lang_var])) word_var
      val law = PURE_ONCE_REWRITE_CONV [re_lang_def] sample
    in
      fn target => INST_TY_TERM (match_term (lhs (concl law)) target) law
    end

  val subset_at = SPEC_ALL reglan_subset_at

  (* Specializing the expanded inclusion would traverse both regexes.
     Instantiate the small rule simultaneously at the endpoints and word. *)
  fun include_at inclusion source destination =
    let
      val left = concl source
      val (_, result) = dest_imp (concl subset_at)
      val instance = INST_TY_TERM
        (match_term result (mk_imp (left, destination))) subset_at
    in
      MP (MP instance inclusion) source
    end

  (* Memberships can describe one residual word after a solver moves
     literal ends between the string and the regular expression. *)
  fun shifted relation s (facts, right) =
    let
      fun prepare tm =
        let
          val (word, regex) = dest_member tm
          val prefix as (_, rest, _) = literal_prefix word
        in (tm, regex, prefix, literal_suffix rest) end

      val target as (_, _, (codes, rest, _), (suffix, tail, _)) =
        prepare right
      val order = Susp.delay SmtReplayTermBridge.new_term_order
      fun same_word (left, right) =
        Portable.pointer_eq (left, right) orelse
        (Susp.force order) (left, right) = EQUAL
      fun align fact =
        let
          val source as (_, _, (p, u, _), (q, v, _)) = prepare (concl fact)
          val backwards = not (null suffix andalso null q)
          val aligned =
            same_word (if backwards then (tail, v) else (rest, u))
          val literal_end =
            not (null codes andalso null p andalso null suffix andalso null q)
        in
          if aligned then
            SOME (source, fact, backwards,
                  literal_end orelse listSyntax.is_nil rest)
          else NONE
        end
      val sources = List.mapPartial align facts
      val _ = if List.exists #4 sources then ()
        else raise ERR "shifted" "no aligned membership with a literal end"
      val backwards = List.exists #3 sources
      val word = if backwards then tail else rest
      fun align_word theorem =
        let val (language, residual) = dest_comb (rhs (concl theorem)) in
          if Portable.pointer_eq (residual, word) then theorem
          else TRANS theorem (AP_TERM language
            (SmtReplayTermBridge.nodewise_equality residual word))
        end
      fun read (tm, regex, prefix, suffix) =
        let val (state, rest, prove) = read_prefix s tm regex prefix in
          if backwards then
            let val (result, exchange) = read_suffix s state rest suffix in
              (result, fn () =>
                align_word (compose_membership (prove ()) (exchange ())))
            end
          else (state, fn () => align_word (prove ()))
        end

      val (y, prove_right) = read target
      fun source (input, fact, _, _) =
        let val (x, prove) = read input
        in (x, fn () => EQ_MP (prove ()) fact) end
      fun intersect ((a, left), (b, right)) =
        let
          val (joined, proof) = inter s (a, b)
          val link = later s proof
          fun prove () =
            let
              val equivalent = link ()
              val opening = membership (equiv_lhs (concl equivalent)) word
              val rule = intersection_at opening
              val both = EQ_MP (SYM rule) (CONJ (left ()) (right ()))
            in EQ_MP (language_at equivalent word) both end
        in (joined, prove) end
    in
      case (relation, sources) of
        (Equivalence, [(input, _, _, _)]) =>
          let
            val (x, prove_left) = read input
            val related = relate s Equivalence (x, y)
            val () = conclude s
          in TRANS (prove_left ())
            (TRANS (language_at (related ()) word) (SYM (prove_right ()))) end
      | (Inclusion, first :: rest) =>
          let
            val (x, prove_left) =
              List.foldl (fn (fact, joined) => intersect (joined, source fact))
                (source first) rest
            val related = relate s Inclusion (x, y)
            val () = conclude s
          in
            let val right = prove_right () in
              EQ_MP (SYM right)
                (include_at (related ()) (prove_left ()) (rhs (concl right)))
            end
          end
      | _ => raise ERR "shifted" "expected a membership premise"
    end

  fun shifted_equiv (left, right) =
    with_nullability (shifted Equivalence) ([ASSUME left], right)

  fun shifted_implication facts right =
    with_nullability (shifted Inclusion) (facts, right)

end
