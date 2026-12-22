(* Proof-local Boolean graph construction shared by checked SAT clients.
   Definitions and substitutions are search data; callers must reconstruct
   and check their instantiated definitions and final theorem endpoints. *)
structure SmtBooleanGraph =
struct
  val ERR = Feedback.mk_HOL_ERR "SmtBooleanGraph"
  val bucket_count = 16381
  val same = Library.same_term
  val hash = Library.term_hash bucket_count

  local
    datatype 'a bucket =
        Small of (Term.term * 'a) * (Term.term * 'a) list
      | Indexed of (Term.term * 'a) *
          (word,(Term.term * 'a) list) Redblackmap.dict

    (* Follow two operand paths, so shared subtrees are never unfolded.
       Abstractions stop the walk and cannot expose bound-variable names. *)
    fun spine_key term =
      let
        fun sample first depth current =
          if Term.is_comb current then
            let
              val (operator,operand) = Term.dest_comb current
              val next = if first andalso Term.is_comb operator
                         then Term.rand operator else operand
            in sample first (depth + 0w1) next end
          else depth * 0w16381 + Word.fromInt (hash 0 current)
      in sample true 0w0 term * 0w65599 + sample false 0w0 term end
  in
  fun new {chunk_depth, stops, stop_conversion, leaf, unfold} =
    let
      val memo = ref (Redblackmap.mkDict Int.compare)
      val leaves = ref (Redblackmap.mkDict Int.compare)
      val nodes = ref 0
      val leaf_count = ref 0
      val definitions = ref
        ([] : (Term.term * Term.term * Thm.thm option) list)
      val substitutions = ref
        ([] : {redex : Term.term, residue : Term.term} list)
      fun find _ [] = NONE
        | find tm ((saved,result) :: rest) =
            if same saved tm then SOME result else find tm rest
      fun add (entry as (term,_),index) =
        Redblackmap.insertWith (fn (entries,_) => entry :: entries)
          (index,spine_key term,[entry])
      fun seek index tm =
        case Redblackmap.peek (index,spine_key tm) of
            NONE => NONE
          | SOME entries => find tm entries
      (* Build the secondary index only after a lookup crosses twelve
         entries. Homogeneous graphs can accumulate large buckets while
         finding their shared operands in the newest entry. *)
      fun scan_small table key first entries tm =
        let
          fun scan _ [] = NONE
            | scan 0 _ =
                let
                  val index = List.foldr add (Redblackmap.mkDict Word.compare)
                    (first :: entries)
                  val _ = table := Redblackmap.insert (!table,key,
                    Indexed (first,index))
                in seek index tm end
            | scan limit ((saved,result) :: rest) =
                if same saved tm then SOME result else scan (limit - 1) rest
        in scan 11 entries end
      fun peek table key tm =
        case Redblackmap.peek (!table,key) of
            NONE => NONE
          | SOME (Small (first as (saved,result),rest)) =>
              if same saved tm then SOME result
              else scan_small table key first rest tm
          | SOME (Indexed ((last,result),index)) =>
              if Portable.pointer_eq (last,tm) then SOME result
              else seek index tm
      fun insert table key tm result =
        let
          val entry = (tm,result)
          fun extend (Small (first,rest),_) = Small (entry,first :: rest)
            | extend (Indexed (_,index),_) = Indexed (entry,add (entry,index))
        in table := Redblackmap.insertWith extend (!table,key,Small (entry,[]))
        end
      fun variable tm =
        let val result = Term.genvar Type.bool in
          substitutions := {redex = result, residue = tm} :: !substitutions;
          result
        end
      fun opaque tm =
        let
          val canonical = leaf tm
          val _ = same canonical tm orelse
            raise ERR "new" "opaque leaf canonicalization changed its term"
          val key = hash 4 canonical
        in case peek leaves key canonical of
            SOME result => result
          | NONE =>
              let val result = variable canonical in
                insert leaves key canonical result;
                leaf_count := !leaf_count + 1;
                result
              end
        end
      fun bridge source theorem =
        let val (left, right) = boolSyntax.dest_eq (Thm.concl theorem) in
          if same left source andalso Term.type_of right = Type.bool andalso
              List.null (Thm.hyp theorem) then () else
            raise ERR "new" "invalid graph conversion endpoints/hypotheses";
          Library.check_oracle_tags "SmtBooleanGraph" "conversion" theorem;
          right
        end
      fun circuit_depth depth tm =
        let val key = hash 4 tm in
         case peek memo key tm of
          SOME result => result
        | NONE =>
            let
              val _ = Term.type_of tm = Type.bool orelse
                raise ERR "new" "non-Boolean circuit node"
              fun internal_with proof skeleton =
                let val result = variable tm in
                  definitions :=
                    (tm, boolSyntax.mk_eq (result, skeleton), proof) ::
                    !definitions;
                  result
                end
              fun internal skeleton =
                case chunk_depth of
                  NONE => internal_with NONE skeleton
                | SOME limit => if depth >= limit then
                    internal_with NONE skeleton else skeleton
              val next_depth = case chunk_depth of NONE => 0
                | SOME limit => if depth >= limit then 0 else depth + 1
              fun child term = circuit_depth next_depth term
              fun converted conversion =
                case conversion tm of
                  NONE => opaque tm
                | SOME theorem =>
                    let val residue = bridge tm theorem in
                      if same tm residue then opaque tm
                      else internal_with (SOME theorem)
                        (circuit_depth 0 residue)
                    end
              val result =
                if List.exists (same tm) stops then converted stop_conversion
                else if same tm boolSyntax.T orelse same tm boolSyntax.F then tm
                else if boolSyntax.is_neg tm then
                  internal (boolSyntax.mk_neg (child (boolSyntax.dest_neg tm)))
                else if boolSyntax.is_conj tm then
                  let val (left, right) = boolSyntax.dest_conj tm in
                    internal (boolSyntax.mk_conj (child left, child right)) end
                else if boolSyntax.is_disj tm then
                  let val (left, right) = boolSyntax.dest_disj tm in
                    internal (boolSyntax.mk_disj (child left, child right)) end
                else if boolSyntax.is_imp tm then
                  let val (left, right) = boolSyntax.dest_imp tm in
                    internal (boolSyntax.mk_imp (child left, child right)) end
                else if boolSyntax.is_eq tm andalso
                    Term.type_of (boolSyntax.lhs tm) = Type.bool then
                  let val (left, right) = boolSyntax.dest_eq tm in
                    internal (boolSyntax.mk_eq (child left, child right)) end
                else if boolSyntax.is_cond tm then
                  let val (condition, yes, no) = boolSyntax.dest_cond tm in
                    internal (boolSyntax.mk_cond
                      (child condition, child yes, child no)) end
                else converted unfold
              val _ = insert memo key tm result
              val _ = nodes := !nodes + 1
            in result end
         end
    in
      {circuit = circuit_depth 0,
       definitions = fn () => List.rev (!definitions),
       substitutions = fn () => !substitutions,
       counts = fn () => {nodes = !nodes, leaves = !leaf_count}}
    end
  end

  (* Convert only admitted graph definitions.  The output is a graph root,
     including a gate for an implication; a compound formula must not be
     passed as an opaque DIMACS literal. *)
  fun prove_cnf_using profile {definitions, substitutions, root} =
    let
      val equivalence = profile "cnf" (fn () =>
        SmtCircuitSat.balanced_equivalences (List.map
          (SmtCircuitSat.definition_cnf o #2) definitions))
      val (definition_term, cnf) = boolSyntax.dest_eq (Thm.concl equivalence)
      val law = profile "sat" (fn () =>
        if List.null definitions then
          let val theorem = HolSatLib.SAT_PROVE_ONLY root
              val _ = if null (Thm.hyp theorem) then () else
                raise ERR "prove_cnf_using" "SAT proof retained assumptions"
              val _ = Library.check_oracle_tags
                "SmtBooleanGraph" "SAT proof" theorem
          in theorem end
        else
          let val implication = SmtCircuitSat.prove_cnf (cnf, root) in
            SmtReplayRuleObservation.DISCH definition_term
              (SmtReplayRuleObservation.MP implication
                (SmtReplayRuleObservation.EQ_MP equivalence
                  (SmtReplayRuleObservation.ASSUME definition_term)))
          end)
      val instantiated = profile "instantiate"
        (fn () => SmtReplayRuleObservation.INST substitutions law)
    in
      if List.null definitions then instantiated else
        profile "discharge" (fn () =>
          let
            val antecedent = #1
              (boolSyntax.dest_imp (Thm.concl instantiated))
            val equations = boolSyntax.strip_conj antecedent
            fun prove_definition ((original, _, bridge), equation) =
              let
                val (left, right) = boolSyntax.dest_eq equation
                val proof = case bridge of
                    NONE => SmtReplayRuleObservation.ALPHA left right
                  | SOME theorem => SmtReplayRuleObservation.TRANS
                      (SmtReplayRuleObservation.ALPHA left original)
                      (SmtReplayRuleObservation.TRANS theorem
                        (SmtReplayRuleObservation.ALPHA
                          (boolSyntax.rhs (Thm.concl theorem)) right))
              in proof end
            val proofs = ListPair.mapEq prove_definition
              (definitions, equations)
            val conjunction = SmtCircuitSat.balanced_conjunction proofs
          in SmtReplayRuleObservation.MP instantiated conjunction end)
    end

  (* The owned graph route retains operator structure until the compact
     Boolean schemas have been checked. It uses the same direct CNF/SAT
     procedure as the term adapter above. All SAT operands are node names;
     the only expanded instantiation is the completed block's realization.
     Entry-point DAG/type admission remains the caller's existing contract. *)
  local
    open SmtReplayGraph SmtReplayProof
    structure G = SmtReplayGraph
  in
  (* Supported gates take at most three operands. A longer application
     cannot be a gate, regardless of the head at the end of its spine. *)
  fun bounded_gate_application graph node =
    let
      fun spine fuel node arguments =
        case G.view graph node of
          G.Application (operator, operand) =>
            if fuel = 0 then NONE
            else spine (fuel - 1) operator (operand :: arguments)
        | G.Constant _ => SOME (G.representative graph node, arguments)
        | _ => NONE
    in spine 3 node [] end

  end
end
