(* Ordered occurrences stay opaque, even when a literal is a disjunction.
   Hashes index terms; only typed alpha-equality and kernel rules prove
   facts. *)
structure SmtClause :> SmtClause =
struct
  val ERR = Feedback.mk_HOL_ERR "SmtClause"
  val bucket_count = 4093
  val same = Library.same_term
  val hash = Library.term_hash bucket_count

  type occurrence = {literal : Term.term, negative : bool, atom : Term.term}
  datatype clause = Clause of
    {literals : Term.term list, thm : Thm.thm,
     index : (int, (Term.term * int) list) Redblackmap.dict}
  fun term [] = boolSyntax.F
    | term [literal] = literal
    | term (literal :: rest) = boolSyntax.mk_disj (literal, term rest)
  fun literals (Clause {literals, ...}) = literals
  fun theorem (Clause {thm, ...}) = thm
  fun occurrence literal =
    case Lib.total boolSyntax.dest_neg literal of
      SOME atom => {literal = literal, negative = true, atom = atom}
    | NONE => {literal = literal, negative = false, atom = literal}
  fun check_endpoint endpoint thm =
    (if same endpoint (Thm.concl thm) then ()
     else raise ERR "from_literals" "clause/theorem endpoint mismatch";
     Library.check_oracle_tags "SmtClause" "clause" thm)
  fun from_literals literals thm =
    let
      val _ = List.all (fn tm => Term.type_of tm = Type.bool) literals orelse
        raise ERR "from_literals" "non-Boolean literal occurrence"
      val _ = check_endpoint (term literals) thm
      (* Prepend from right to left so lookup can stop at the first
         matching source occurrence, including in duplicate-heavy clauses. *)
      fun add (literal, (position, index)) =
        let
          val key = hash 6 literal
          val first = position - 1
        in (first, Redblackmap.insertWith (fn (saved, entry) => entry @ saved)
          (index, key, [(literal, first)])) end
      val (_, index) = List.foldr add
        (List.length literals, Redblackmap.mkDict Int.compare) literals
    in Clause {literals = literals, thm = thm, index = index} end
  (* The occurrence list and its Boolean types were checked when indexed.
     Check the replacement theorem against that same typed endpoint. *)
  fun replace_theorem (Clause {literals,thm = previous,index}) thm =
    (check_endpoint (Thm.concl previous) thm;
     Clause {literals = literals,thm = thm,index = index})
  fun find literal (Clause {index, ...}) =
    let val key = hash 6 literal in
      Option.map #2 (List.find (fn (saved, _) => same saved literal)
        (Option.getOpt (Redblackmap.peek (index, key), [])))
    end
  fun contains literal clause = Option.isSome (find literal clause)

  val swap = Library.specialised_law boolTheory.DISJ_COMM
  val move = Library.specialised_law HolSmtTheory.clause_move
  val associate = Library.specialised_law HolSmtTheory.clause_associate
  val right_false = cooperTheory.F_or_r
  val left_false = cooperTheory.F_or_l
  val positive_resolution =
    Library.specialised_law HolSmtTheory.clause_positive_resolution
  val negative_resolution =
    Library.specialised_law HolSmtTheory.clause_negative_resolution

  (* Move exactly the indexed occurrence.  Each recursive step uses a small
     general equality; it never reinterprets a literal's internal syntax. *)
  fun extract 0 [literal] _ =
        ([], SmtReplayRuleObservation.SYM
          (SmtReplayRuleObservation.SPEC literal right_false))
    | extract 0 (_ :: rest) source =
        (rest, SmtReplayRuleObservation.REFL source)
    | extract position (literal :: rest) source =
        let
          val (remaining, tail_eq) =
            extract (position - 1) rest (#2 (boolSyntax.dest_disj source))
          val result =
            if List.null remaining then
              Library.law_specl swap
                [literal, boolSyntax.lhs (Thm.concl tail_eq)]
            else
              let
                val (pivot, suffix) =
                  boolSyntax.dest_disj (boolSyntax.rhs (Thm.concl tail_eq))
                val lifted = Conv.RAND_CONV (fn _ => tail_eq) source
                val moved = Library.law_specl move [literal, pivot, suffix]
              in SmtReplayRuleObservation.TRANS lifted moved end
        in (literal :: remaining, result) end
    | extract _ [] _ = raise ERR "extract" "invalid literal occurrence"

  fun merge left right left_term right_term =
    let
      fun nonempty [_] source = SmtReplayRuleObservation.REFL
            (boolSyntax.mk_disj (source, right_term))
        | nonempty (literal :: rest) source =
            let
              val (_, suffix) = boolSyntax.dest_disj source
              val associated =
                Library.law_specl associate [literal, suffix, right_term]
              val tail_eq = nonempty rest suffix
              val lifted = Conv.RAND_CONV (fn _ => tail_eq)
                (boolSyntax.rhs (Thm.concl associated))
            in SmtReplayRuleObservation.TRANS associated lifted end
        | nonempty [] _ = raise ERR "merge" "expected nonempty clause"
    in case (left, right) of
        ([], _) => SmtReplayRuleObservation.SPEC right_term left_false
      | (_, []) => SmtReplayRuleObservation.SPEC left_term right_false
      | _ => nonempty left left_term
    end

  fun resolve pivot first second =
    let
      val {negative, atom, ...} = occurrence pivot
      val opposite = if negative then atom else boolSyntax.mk_neg atom
    in
      case (find pivot first, find opposite second) of
        (SOME first_index, SOME second_index) =>
          let
            val first_thm = theorem first
            val (left, first_eq) =
              extract first_index (literals first) (Thm.concl first_thm)
            val second_thm = theorem second
            val (right, second_eq) =
              extract second_index (literals second) (Thm.concl second_thm)
            fun residual equality =
              #2 (boolSyntax.dest_disj (boolSyntax.rhs (Thm.concl equality)))
            val left_term = residual first_eq
            val right_term = residual second_eq
            val law = Library.law_specl
              (if negative then negative_resolution else positive_resolution)
              [atom, left_term, right_term]
            val resolved = SmtReplayRuleObservation.MP
              (SmtReplayRuleObservation.MP law
                (SmtReplayRuleObservation.EQ_MP
                  first_eq first_thm))
              (SmtReplayRuleObservation.EQ_MP
                second_eq second_thm)
            val merged = SmtReplayRuleObservation.EQ_MP
              (merge left right left_term right_term) resolved
          in SOME (from_literals (left @ right) merged) end
      | _ => NONE
    end

  (* An absent pivot permits retaining a complete premise, then weakening
     it to the recorded target.  It cannot justify deleting any of that
     premise's literals.  Retain the other premise's hypotheses explicitly. *)
  fun resolve_or_weaken pivot first second =
    case resolve pivot first second of
      SOME result => result
    | NONE =>
        let
          val {negative, atom, ...} = occurrence pivot
          val opposite = if negative then atom else boolSyntax.mk_neg atom
          fun retain projection clause =
            replace_theorem clause
              (projection (SmtReplayRuleObservation.CONJ
                (theorem first) (theorem second)))
        in
          case resolve opposite first second of
            SOME result => result
          | NONE =>
              if not (contains pivot first) then
                retain SmtReplayRuleObservation.CONJUNCT1 first
              else retain SmtReplayRuleObservation.CONJUNCT2 second
        end

  (* Reordering, contraction and weakening are checked by mapping each
     explicit source occurrence to an exact target occurrence.  Missing
     occurrences decline before any recursive theorem is built. *)
  fun align target source =
    let
      val target_term = term target
      val source_thm = theorem source
      fun insert literal position =
        let
          fun introduce 0 [_] _ thm = thm
            | introduce 0 (_ :: _) suffix thm =
                SmtReplayRuleObservation.DISJ1 thm
                  (#2 (boolSyntax.dest_disj suffix))
            | introduce n (head :: rest) suffix thm =
                SmtReplayRuleObservation.DISJ2 head
                  (introduce (n - 1) rest
                    (#2 (boolSyntax.dest_disj suffix)) thm)
            | introduce _ [] _ _ =
                raise ERR "align" "invalid target occurrence"
        in if position < 0 then
             SmtReplayRuleObservation.D_CONTR target_term
               (SmtReplayRuleObservation.ASSUME literal)
           else introduce position target target_term
             (SmtReplayRuleObservation.ASSUME literal) end
      fun derive [] [] thm =
            SmtReplayRuleObservation.D_CONTR target_term thm
        | derive [literal] [SOME position] thm =
            SmtReplayRuleObservation.D_PROVE_HYP thm
              (insert literal position)
        | derive (literal :: rest) (SOME position :: positions) thm =
            SmtReplayRuleObservation.DISJ_CASES thm
              (insert literal position)
              (derive rest positions (SmtReplayRuleObservation.ASSUME
                (#2 (boolSyntax.dest_disj (Thm.concl thm)))))
        | derive _ _ _ = raise ERR "align" "invalid occurrence mapping"
    in
      if same target_term (Thm.concl source_thm) then
        SOME (from_literals target source_thm)
      else
        let
          val destination = from_literals target
            (SmtReplayRuleObservation.ASSUME target_term)
          val source_literals = literals source
          val mapping = List.map (fn literal =>
            if same literal boolSyntax.F then SOME (~1)
            else find literal destination) source_literals
        in
          if List.all Option.isSome mapping then
            SOME (replace_theorem destination
              (derive source_literals mapping source_thm))
          else NONE
        end
    end

  (* Prove in a Boolean schema with one balanced root assumption.  Actual
     atoms are substituted once, after the supplied pivot chain and target
     alignment have been checked.  The final MP checks the instantiated
     root against the balanced conjunction of the actual premise theorems. *)
  fun resolve_chain {pivots, premises, target} =
    let
      val _ = List.length pivots + 1 = List.length premises orelse
        raise ERR "resolve_chain" "pivot/premise arity mismatch"
      val atoms = ref (Redblackmap.mkDict Int.compare)
      val substitutions = ref []
      fun atom tm =
        if same tm boolSyntax.T orelse same tm boolSyntax.F then tm
        else
          let val key = hash 6 tm
              val bucket = Option.getOpt (Redblackmap.peek (!atoms, key), [])
          in case List.find (fn (saved, _) => same saved tm) bucket of
              SOME (_, variable) => variable
            | NONE =>
                let val variable = Term.genvar Type.bool
                in
                  atoms := Redblackmap.insert (!atoms, key,
                    (tm, variable) :: bucket);
                  substitutions := {redex = variable, residue = tm} ::
                    !substitutions;
                  variable
                end
          end
      fun literal tm = case Lib.total boolSyntax.dest_neg tm of
          SOME body => boolSyntax.mk_neg (atom body)
        | NONE => atom tm
      val sources = List.map (List.map literal o literals) premises
      val signed_pivots = List.map literal pivots
      val destination = Option.map (List.map literal) target
      val root =
        SmtCircuitSat.balanced_conjunction_term (List.map term sources)
      fun projections 0 clauses _ result = (clauses, result)
        | projections 1 (literals :: rest) thm result =
            (rest, from_literals literals thm :: result)
        | projections count clauses thm result =
            let
              val half = count div 2
              val (remaining, result) = projections half clauses
                (SmtReplayRuleObservation.CONJUNCT1 thm) result
            in projections (count - half) remaining
              (SmtReplayRuleObservation.CONJUNCT2 thm) result end
      val (_, reversed) = projections (List.length sources) sources
        (SmtReplayRuleObservation.ASSUME root) []
      val schema_premises = List.rev reversed
      (* Intermediate resolvents can contain several copies of the next
         pivot. With an explicit destination we can factor those copies
         before resolving and still check the final occurrence list.
         Preserve multiplicity when it determines the inferred result. *)
      fun factor pivot (clause as Clause {literals, index, ...}) =
        if not (Option.isSome destination) then clause
        else
          let
            val bucket = Option.getOpt (Redblackmap.peek (index, hash 6 pivot),
                                        [])
          in
            case List.filter (fn (lit, _) => same lit pivot) bucket of
              _ :: _ :: _ =>
                let val rest = List.filter (fn lit => not (same lit pivot))
                      literals
                in Option.getOpt (align (pivot :: rest) clause, clause) end
            | _ => clause
          end
      val result = case schema_premises of
          [] => raise ERR "resolve_chain" "empty premise list"
        | first :: rest => List.foldl
            (fn ((next, pivot), accumulated) =>
              resolve_or_weaken pivot (factor pivot accumulated) next)
            first (ListPair.zip (rest, signed_pivots))
      val aligned = case destination of
          NONE => SOME result
        | SOME literals => align literals result
      (* A resolved literal may itself be the entire recorded disjunction.
         Its source occurrence remains opaque, but the recorded target can
         supply new outer boundaries when the instantiated HOL endpoints
         agree exactly.  This needs no theory normalization or SAT search. *)
      val checked = case aligned of
          SOME clause => SOME (clause, NONE)
        | NONE => case target of
            NONE => NONE
          | SOME target_literals =>
              if same (Term.subst (!substitutions) (term (literals result)))
                  (term target_literals) then
                SOME (result, SOME target_literals)
              else NONE
    in case checked of
        NONE => NONE
      | SOME (checked, recorded_literals) =>
          let
            val law = SmtReplayRuleObservation.DISCH
              root (theorem checked)
            val _ = List.null (Thm.hyp law) orelse
              raise ERR "resolve_chain" "schema retained extra hypotheses"
            val instantiated =
              SmtReplayRuleObservation.INST (!substitutions) law
            val actual_roots = SmtCircuitSat.balanced_conjunction
              (List.map theorem premises)
            val result = SmtReplayRuleObservation.MP
              instantiated actual_roots
            val literals = case recorded_literals of
                SOME literals => literals
              | NONE => List.map (Term.subst (!substitutions))
                  (literals checked)
          in SOME (from_literals literals result) end
    end

  fun new_normalizer conversion =
    let
      val saved = ref (Redblackmap.mkDict Int.compare)
      val size = ref 0
      fun literal_bridge literal =
        let
          val key = hash 6 literal
          val bucket = Option.getOpt (Redblackmap.peek (!saved, key), [])
        in
          case List.find (fn (source, _) => same source literal) bucket of
            SOME (_, bridge) => bridge
          | NONE =>
              let
                val bridge = conversion literal
                  handle Conv.UNCHANGED =>
                    SmtReplayRuleObservation.REFL literal
                val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl bridge)
                val _ = same lhs literal andalso
                    Term.type_of rhs = Type.bool andalso
                    List.null (Thm.hyp bridge) orelse
                  raise ERR "new_normalizer_using"
                    "literal normalization has invalid endpoints/hypotheses"
                val _ = Library.check_oracle_tags
                  "SmtClause" "literal normalization" bridge
                val bucket = if !size < bucket_count then bucket else
                  (saved := Redblackmap.mkDict Int.compare; size := 0; [])
                val _ = saved := Redblackmap.insert (!saved, key,
                  (literal, bridge) :: bucket)
                val _ = size := !size + 1
              in bridge end
        end
      val disjunction = Term.rator (Term.rator
        (boolSyntax.mk_disj (boolSyntax.T, boolSyntax.T)))
      fun normalize [] =
            ([], SmtReplayRuleObservation.REFL boolSyntax.F)
        | normalize [literal] =
            let val bridge = literal_bridge literal
            in ([boolSyntax.rhs (Thm.concl bridge)], bridge) end
        | normalize (literal :: rest) =
            let
              val bridge = literal_bridge literal
              val (tail, tail_bridge) = normalize rest
              val whole = SmtReplayRuleObservation.MK_COMB
                (SmtReplayRuleObservation.MK_COMB
                  (SmtReplayRuleObservation.REFL disjunction, bridge),
                  tail_bridge)
            in (boolSyntax.rhs (Thm.concl bridge) :: tail, whole) end
    in normalize end

end
