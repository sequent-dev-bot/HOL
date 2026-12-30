(* Checked replay for cvc5's native CPC proof calculus. *)

structure CPC_ProofReplay =
struct

  (* HOL4_CPC_REPLAY_TRACE: "1" traces replay, "full" also each detail. *)
  datatype trace_level = TraceOff | TraceOn | TraceFull
  fun cpc_trace_level () =
    case OS.Process.getEnv "HOL4_CPC_REPLAY_TRACE" of
      SOME "1" => TraceOn
    | SOME "full" => TraceFull
    | _ => TraceOff
  fun cpc_trace_on () = cpc_trace_level () <> TraceOff
  fun cpc_trace_full () = cpc_trace_level () = TraceFull

local
  open CPC_Proof

  val ERR = Feedback.mk_HOL_ERR "CPC_ProofReplay"

  val reglan_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "reglan", Args = []}

  val rare_seq_contains_refl = HolSmtTheory.IS_SUBLIST_refl

  fun profile name f x =
    Profile.profile_with_exn_name name f x

  fun profile_event name = Profile.profile name (fn () => ()) ()

  (* Opt-in diagnostics.  Timers include exceptional exits and never select
     a proof route.  The command loop can enable them for a step interval. *)
  val {get = resolution_profile_enabled,
       flag = resolution_profile_flag, ...} =
    HOLFlags.create_btrace
      ({group = "CPC", name = "resolution_profile"}, false)
  fun resolution_profile name action input =
    if resolution_profile_enabled () then
      profile ("CPC(resolution-detail:" ^ name ^ ")") action input
    else action input
  fun provenance_shape root =
    let
      (* An alias DAG can have an exponentially large unfolded rendering.
         Stop visiting it as soon as the diagnostic reaches its byte cap. *)
      val maximum = 4096
      val remaining = ref maximum
      val pieces = ref []
      exception Truncated
      fun emit text =
        let val size = String.size text in
          if size <= !remaining then
            (pieces := text :: !pieces; remaining := !remaining - size)
          else
            (pieces := String.substring (text, 0, !remaining) :: !pieces;
             raise Truncated)
        end
      fun visit AtomicProvenance = emit "atom"
        | visit (ParameterProvenance name) =
            (emit "parameter("; emit name; emit ")")
        | visit (ArithmeticReductionProvenance _) =
            emit "arithmetic reduction operand syntax"
        | visit (ApplicationProvenance (head, operands)) =
            (emit "application("; emit head; emit ",";
             visit_operands operands; emit ")")
        | visit (BinderProvenance (head, body)) =
            (emit "binder("; emit head; emit ","; visit body; emit ")")
        | visit (BinderBlockProvenance (head, size, body)) =
            (emit "binder-block("; emit head; emit ","; emit (Int.toString size);
             emit ","; visit body; emit ")")
        | visit (EqualityProvenance (left, right)) =
            (emit "equality("; visit left; emit ","; visit right; emit ")")
        | visit (ConjunctionProvenance (_, operands)) =
            (emit "conjunction("; visit_operands operands; emit ")")
        | visit (UnavailableProvenance reason) =
            (emit "unavailable("; emit reason; emit ")")
        | visit (AmbiguousProvenance reason) =
            (emit "ambiguous("; emit reason; emit ")")
      and visit_operands [] = ()
        | visit_operands [last] = visit last
        | visit_operands (first :: rest) =
            (visit first; emit ","; visit_operands rest)
      fun finish suffix = String.concat (List.revAppend (!pieces, suffix))
    in
      (visit root; finish [])
      handle Truncated => SmtResource.bounded_text maximum (finish ["..."])
    end

  (* Exact provenance that proves an occurrence contains no conjunction can
     be represented by the atomic no-conjunction marker once it enters the
     live step table.  Parsed command occurrences remain fully structured,
     so a later CONG still has the exact source tree it must rewrite.  An
     unavailable or ambiguous occurrence is deliberately not compacted: it
     may contain a conjunction and must continue to fail closed. *)
  val provenance_bucket_count = 4093

  fun provenance_bucket item =
    let
      (* Bucket hints must stay cheap on wide occurrences or long names:
         a shared occurrence can be looked up once per incoming edge. *)
      fun string_hash string =
        let
          val limit = Int.min (String.size string, 32)
          fun loop index hash =
            if index = limit then hash
            else loop (index + 1)
              ((hash * 33 + Char.ord (String.sub (string, index))) mod
               provenance_bucket_count)
        in loop 0 5381 end
      fun arity 0 _ = 0
        | arity _ [] = 0
        | arity left (_ :: rest) = 1 + arity (left - 1) rest
      val code = case item of
          AtomicProvenance => 0
        | ParameterProvenance name => 59 * string_hash name
        | ArithmeticReductionProvenance _ => 61
        | ApplicationProvenance (head, operands) =>
            17 * string_hash head + arity 8 operands
        | BinderProvenance (head, _) => 31 * string_hash head + 1
        | BinderBlockProvenance (head, size, _) =>
            37 * string_hash head + size
        | EqualityProvenance _ => 41
        | ConjunctionProvenance (_, operands) => 43 + arity 8 operands
        | UnavailableProvenance reason => 47 * string_hash reason
        | AmbiguousProvenance reason => 53 * string_hash reason
    in code mod provenance_bucket_count end

  fun may_hold_conjunction root =
    let
      fun matches (ConjunctionProvenance _) = true
        | matches (UnavailableProvenance _) = true
        | matches (AmbiguousProvenance _) = true
        | matches _ = false
      exception UseDAG
      val branches = ref 16
      fun branch () =
        if !branches = 0 then raise UseDAG
        else branches := !branches - 1
      fun visit_small item =
        case item of
           ApplicationProvenance (_, [child]) => visit_small child
         | BinderProvenance (_, body) => visit_small body
         | BinderBlockProvenance (_, _, body) => visit_small body
         | ApplicationProvenance (_, operands) => visit_children operands
         | ConjunctionProvenance _ => true
         | EqualityProvenance (left, right) => visit_pair left right
         | _ => matches item
      and visit_children [left, right] = visit_pair left right
        | visit_children children = (branch (); List.exists visit_small children)
      and visit_pair left right =
        if Portable.pointer_eq (left, right) then visit_small left
        else (branch (); visit_small left orelse visit_small right)
      fun children item =
        case item of
          ApplicationProvenance (_, operands) => operands
        | BinderProvenance (_, body) => [body]
        | BinderBlockProvenance (_, _, body) => [body]
        | EqualityProvenance (left, right) => [left, right]
        | ConjunctionProvenance (_, operands) => operands
        | _ => []
      fun visit_dag () =
        let
          (* Keep the unfolded walk advancing on memo lookups and
             collisions. Identical bucket hints cannot force quadratic
             work on an unshared tree. *)
          exception TreeComplete of bool
          val pending = ref [[root]]
          fun push [] rest = rest
            | push items rest = items :: rest
          fun advance () =
            let
              fun step 0 rest = pending := rest
                | step _ [] = raise TreeComplete false
                | step n ((item :: siblings) :: rest) =
                    if matches item then raise TreeComplete true
                    else step (n - 1)
                      (push (children item) (push siblings rest))
                | step n ([] :: rest) = step n rest
            in step 4 (!pending) end
          val {peek,put} = SmtSkeletonProve.new_sparse_buckets
            provenance_bucket_count
          fun visit AtomicProvenance = false
            | visit item =
                let
                  val _ = advance ()
                  val bucket = provenance_bucket item
                  fun entries () = Option.getOpt (peek bucket, [])
                  fun same saved =
                    (advance (); Portable.pointer_eq (item, saved))
                in
                  if List.exists same (entries ()) then false
                  else if matches item orelse
                          List.exists visit (children item) then true
                  else (put (bucket, item :: entries ()); false)
                end
        in visit root handle TreeComplete found => found end
    in visit_small root handle UseDAG => visit_dag () end

  fun definitely_no_conjunction AtomicProvenance = true
    | definitely_no_conjunction root = not (may_hold_conjunction root)

  (* Live metadata retains equality endpoints and source binder blocks because
     semantic rules consume those exact boundaries even when no conjunction
     occurs below them.  Other conjunction-irrelevant application and binder
     shells can still be collapsed to keep large arithmetic proofs bounded. *)
  fun compact_live_provenance AtomicProvenance = AtomicProvenance
    | compact_live_provenance (item as UnavailableProvenance _) = item
    | compact_live_provenance (item as AmbiguousProvenance _) = item
    | compact_live_provenance
        (item as EqualityProvenance (AtomicProvenance, AtomicProvenance)) =
        item
    | compact_live_provenance provenance =
    let
      val {peek,put} = SmtSkeletonProve.new_sparse_buckets
        provenance_bucket_count
      fun entries bucket = Option.getOpt (peek bucket, [])
      fun lookup [] _ = NONE
        | lookup ((saved, result) :: rest) item =
            if Portable.pointer_eq (saved, item) then SOME result
            else lookup rest item
      fun summarize item =
        let
          val bucket = provenance_bucket item
        in
          case lookup (entries bucket) item of
            SOME result => result
          | NONE =>
              let
                val result =
                  case item of
                    AtomicProvenance => (AtomicProvenance, true, false)
                  | ParameterProvenance _ => (item, true, false)
                  | ArithmeticReductionProvenance _ => (item, true, false)
                  | UnavailableProvenance _ => (item, false, false)
                  | AmbiguousProvenance _ => (item, false, false)
                  | EqualityProvenance (left, right) =>
                      let
                        val (left', left_clear, left_block) = summarize left
                        val (right', right_clear, right_block) =
                          summarize right
                      in
                        (EqualityProvenance (left', right'),
                         left_clear andalso right_clear,
                         left_block orelse right_block)
                      end
                  | ConjunctionProvenance (source, operands) =>
                      let
                        fun ordinary () =
                          let val summaries = List.map summarize operands in
                            (ConjunctionProvenance
                               (source, List.map #1 summaries), false,
                             List.exists #3 summaries)
                          end
                      in
                        case operands of
                          (first as ConjunctionProvenance (_, shared)) ::
                            rest =>
                            (* Recovery can make the outer tail identical to
                               the inner operand list. Its compacted operands
                               and binder summary already cover that tail. *)
                            if Portable.pointer_eq (shared, rest) then
                              (case summarize first of
                                 (first' as ConjunctionProvenance (_, tail),
                                  _, block) =>
                                   (ConjunctionProvenance
                                      (source, first' :: tail), false, block)
                               | _ => ordinary ())
                            else ordinary ()
                        | _ => ordinary ()
                      end
                  | ApplicationProvenance (head, operands) =>
                      let
                        val summaries = List.map summarize operands
                        val clear = List.all #2 summaries
                        val block = List.exists #3 summaries
                        val compact = if clear andalso not block then
                            AtomicProvenance
                          else ApplicationProvenance
                            (head, List.map #1 summaries)
                      in (compact, clear, block) end
                  | BinderProvenance (head, body) =>
                      let
                        val (body', clear, block) = summarize body
                        val compact = if clear andalso not block then
                            AtomicProvenance
                          else BinderProvenance (head, body')
                      in (compact, clear, block) end
                  | BinderBlockProvenance (head, size, body) =>
                      let
                        val (body', clear, _) = summarize body
                      in
                        (BinderBlockProvenance (head, size, body'),
                         clear, true)
                      end
                val _ = put (bucket, (item, result) :: entries bucket)
              in result end
        end
    in #1 (summarize provenance) end

  (* What a term shows about the metadata that it needs, computed once for
     every node of a proof's terms. *)
  type term_shape = {
    conjunction : bool,
    (* A conjunction or disjunction whose last operand is one too: the
       right spine does not give the operand count of its source. *)
    regroups : bool,
    binder : bool
  }

  val plain_shape : term_shape =
    {conjunction = false, regroups = false, binder = false}

  (* The hash looks deep: the many terms of a bit-blasting proof differ only
     far below their roots. *)
  fun new_term_shapes () : term_shape SmtPointerTable.table =
    SmtPointerTable.new
      {hint = SmtReplayImport.pointer_code 24, initial = 7,
       plateau = Array.maxLen}

  val term_shapes = ref (new_term_shapes ())

  fun join_shapes (left : term_shape) (right : term_shape) : term_shape =
    {conjunction = #conjunction left orelse #conjunction right,
     regroups = #regroups left orelse #regroups right,
     binder = #binder left orelse #binder right}

  fun application_shape term (operands : term_shape) =
    let
      fun regroups is_connective =
        is_connective term andalso is_connective (Term.rand term)
    in
      if boolSyntax.is_conj term then
        join_shapes operands {conjunction = true,
          regroups = regroups boolSyntax.is_conj, binder = false}
      else if regroups boolSyntax.is_disj then
        join_shapes operands
          {conjunction = false, regroups = true, binder = false}
      else operands
    end

  (* Opening a binder copies its body as a tree, so no node below it is
     shared: recording them would only fill the table. *)
  fun unshared_shape term =
    if Term.is_comb term then
      let val (operator, operand) = Term.dest_comb term in
        application_shape term
          (join_shapes (unshared_shape operator) (unshared_shape operand))
      end
    else if Term.is_abs term then
      join_shapes {conjunction = false, regroups = false, binder = true}
        (unshared_shape (Term.body term))
    else plain_shape

  fun term_shape term =
    if CPC_ProofParser.is_binder term then
      SmtPointerTable.memo (!term_shapes) term (fn () =>
        let val binder = {conjunction = false, regroups = false, binder = true}
        in
          case CPC_ProofParser.closure_parts term of
            SOME parts => List.foldl (fn (part, shape) =>
              join_shapes (term_shape part) shape) binder parts
          | NONE =>
              (case CPC_ProofParser.open_binder term of
                 SOME {body, ...} => join_shapes binder (term_shape body)
               | NONE => unshared_shape term)
        end)
    else if Term.is_comb term then
      SmtPointerTable.memo (!term_shapes) term (fn () =>
        let val (operator, operand) = Term.dest_comb term in
          application_shape term
            (join_shapes (term_shape operator) (term_shape operand))
        end)
    else plain_shape

  val term_contains_conjunction = #conjunction o term_shape

  (* Later rules read operand counts and binder blocks from metadata only
     where the term does not show them. *)
  fun needs_provenance term =
    let val {regroups, binder, ...} = term_shape term
    in regroups orelse binder end

  (* Sharing in recovered metadata follows actual term pointers. For an
     atomic result there is no table to allocate. *)
  fun new_semantic_provenance_memo () =
    let
      val pending = ref NONE
      fun lookup term = case !pending of
          NONE => NONE
        | SOME memo => SmtPointerTable.lookup memo term
      fun reuse term build =
        case lookup term of
          SOME saved => saved
        | NONE =>
            let
              val provenance = build ()
              val memo = case !pending of SOME saved => saved
                | NONE =>
                    let val fresh = SmtPointerTable.new
                      {hint = SmtReplayImport.pointer_code 4,
                       initial = 7, plateau = 4093}
                    in pending := SOME fresh; fresh end
            in
              SmtPointerTable.insert memo term provenance;
              provenance
            end
    in {lookup = lookup, reuse = reuse} end

  (* A proof step can legitimately omit its raw source occurrence after the
     theorem has been kernel-checked.  The only topology that a later
     conclusion-less CPC rule needs to recover is an AND operand boundary;
     its right-associated HOL encoding is checked directly above.  Keep every
     other shell unavailable.  In particular, do not rebuild equality or
     application trees from a large checked theorem: source-occurrence facts
     are not recoverable from them.  Exact source metadata is instead
     retained by compact_live_provenance, including its AND boundaries. *)
  fun recovered_checked_provenance reason term =
    let
      val {lookup, reuse} = new_semantic_provenance_memo ()
      val leaf = UnavailableProvenance
        ("checked result has no recoverable AND boundary: " ^ reason)
      fun recover term =
        case Lib.total boolSyntax.dest_conj term of
          SOME children => #1 (reuse term (fn () =>
            let val parts = operands children in
              (ConjunctionProvenance (RecoveredConjunction, parts), parts)
            end))
        | NONE => leaf
      and operands (left, right) =
        let
          val first = recover left
          (* Only cache actual nested operand provenance. The suffix of a
             plain right-associated chain need not have its own record. *)
          val rest = case Lib.total boolSyntax.dest_conj right of
              NONE => [leaf]
            | SOME children =>
                (case lookup right of
                   SOME (_, parts) => parts
                 | NONE => operands children)
        in first :: rest end
    in recover term end

  (* After checking conjunction freedom, retain the equality boundaries
     with the same sharing as the source term DAG. *)
  fun semantic_equality_provenance term =
    let
      val {reuse, ...} = new_semantic_provenance_memo ()
      fun recover term =
        case Lib.total boolSyntax.dest_eq term of
          SOME (left, right) => reuse term (fn () =>
            EqualityProvenance (recover left, recover right))
        | NONE => AtomicProvenance
    in recover term end

  (* A theorem containing a conjunction needs occurrence-specific
     provenance to recover its source grouping. *)
  fun conjunction_free_semantic_provenance reason term =
    if term_contains_conjunction term then UnavailableProvenance reason
    else semantic_equality_provenance term

  (* E1(c): repeated-conclusion theorem reuse is a redundant performance
     cache.  It is opt-in because Net matching is structural and can dominate
     replay of a large, already explicit CPC proof DAG.  Actual insert/probe
     work also passes through the one shared fast-path resource boundary
     below. *)
  (* The theorem cache is a replay acceleration only: CPC's explicit premise
     graph is the authoritative liveness relation.  Retain just small,
     hypothesis-free results, whose contexts cannot capture a large scope,
     and periodically replace the cache as a whole.  This keeps memoization
     bounded independently of certificate size without changing which kernel
     theorem a rule is required to reconstruct. *)
  val max_cached_theorem_dag_nodes = 256

  val max_cached_theorem_entries = 1024

  fun cacheable_conclusion term =
    SmtResource.dag_nodes_up_to (max_cached_theorem_dag_nodes + 1) term <=
    max_cached_theorem_dag_nodes

  type cache_stats = {
    enabled : bool,
    hits : int ref,
    misses : int ref,
    cardinality : int ref,
    peak_cardinality : int ref,
    step_cardinality : int ref
  }

  fun new_cache_stats () : cache_stats = {
    enabled = OS.Process.getEnv "HOL4_CPC_THEOREM_CACHE" = SOME "1" andalso
      not (Library.no_fastpath ()),
    hits = ref 0,
    misses = ref 0,
    cardinality = ref 0,
    peak_cardinality = ref 0,
    step_cardinality = ref 0
  }

  type cached_theorem = {
    thm : Thm.thm
  }

  type replay_result = {
    thm : Thm.thm,
    located : located_term,
    clause : SmtClause.clause option
  }

  type replayed_step = {
    rule_name : string,
    result : replay_result,
    occurrences : located_term list option Susp.susp,
    refutation : (Thm.thm * Term.term list) option ref
  }

  (* A refutation belongs to the exact premise, including its hypotheses.
     Replacing or retiring the live step also retires its refutation. *)
  fun unavailable_occurrence reason term : located_term =
    {term = term, provenance = UnavailableProvenance reason}

  fun attach_occurrences reason terms children =
    ListPair.mapEq (fn (t, p) => {term = t, provenance = p}) (terms, children)
    handle ListPair.UnequalLengths =>
      List.map (unavailable_occurrence reason) terms

  fun source_operands rule ({provenance, ...} : located_term) terms =
    let
      val children =
        case (terms, provenance) of
          ([_, _],
           ApplicationProvenance ("=>", first :: (rest as _ :: _ :: _))) =>
            [first, ApplicationProvenance ("=>", rest)]
        | ([_, _], ApplicationProvenance ("xor", (items as _ :: _ :: _))) =>
            (case List.rev items of
               last :: (prefix as _ :: _ :: _) =>
                 [ApplicationProvenance ("xor", List.rev prefix), last]
             | _ => items)
        | (_, ApplicationProvenance (_, children)) => children
        | (_, ConjunctionProvenance (_, children)) => children
        | (_, EqualityProvenance (left, right)) => [left, right]
        | _ => []
    in
      attach_occurrences (rule ^ " lacks operand provenance") terms children
    end

  fun binary_occurrences name dest (source : located_term) =
    let
      val (left, right) = dest (#term source)
    in
      case source_operands name source [left, right] of
        [left, right] => (left, right)
      | _ => raise ERR name "expected two operands"
    end

  fun negate_occurrence ({term, provenance} : located_term) : located_term =
    {term = boolSyntax.mk_neg term,
     provenance = ApplicationProvenance ("not", [provenance])}

  fun resolution_occurrences ({provenance, ...} : located_term) terms =
    let val reason = "clause lacks child occurrence provenance" in
      case provenance of
        ApplicationProvenance ("or", operands) =>
          attach_occurrences reason terms operands
      | _ =>
          case terms of
            [only] => [{term = only, provenance = provenance}]
          | _ => List.map (unavailable_occurrence reason) terms
    end

  fun replayed_step name (result : replay_result) : replayed_step =
    {rule_name = name, result = result,
     occurrences = Susp.delay (fn () => Option.map
       (resolution_occurrences (#located result) o SmtClause.literals)
       (#clause result)),
     refutation = ref NONE}

  fun result_theorem ({thm, ...} : replay_result) = thm

  fun result_located ({located, ...} : replay_result) = located

  fun result_provenance result = #provenance (result_located result)

  fun step_theorem ({result, ...} : replayed_step) = result_theorem result

  fun step_located ({result, ...} : replayed_step) = result_located result

  fun step_provenance step = #provenance (step_located step)

  fun clause_from_located theorem (located : located_term) =
    if not (Term.aconv (Thm.concl theorem) (#term located)) then NONE
    else Option.map (fn literals => SmtClause.from_literals literals theorem)
      (source_clause_literals located)

  fun exact_result provenance theorem : replay_result =
    let
      val term = Thm.concl theorem
      val clause = clause_from_located theorem
        {term = term, provenance = provenance}
      val provenance =
        case provenance of
          UnavailableProvenance reason =>
            recovered_checked_provenance reason term
        | AmbiguousProvenance reason =>
            if term_contains_conjunction term then AmbiguousProvenance reason
            else semantic_equality_provenance term
        | exact => exact
    in
      {thm = theorem, located = {term = term, provenance = provenance},
       clause = clause}
    end

  fun unavailable_result reason theorem =
    exact_result (UnavailableProvenance reason) theorem

  (* Use when a rule intentionally declines semantic occurrence recovery.
     Unlike [unavailable_result], this does not scan a potentially shared DAG
     merely to discover that its result contains no conjunction. *)
  fun raw_unavailable_result reason theorem = {
    thm = theorem,
    located = {term = Thm.concl theorem,
      provenance = UnavailableProvenance reason},
    clause = NONE
  }

  fun located_result where_ theorem (located : located_term) =
    if Term.aconv (Thm.concl theorem) (#term located) then
      {thm = theorem, located = located,
       clause = clause_from_located theorem located}
    else raise ERR where_
      ("CPC theorem/result provenance mismatch: theorem=" ^
       Library.term_to_string (Thm.concl theorem) ^ "; located=" ^
       Library.term_to_string (#term located))

  fun clause_occurrence_result name theorem
      (occurrences : located_term list) : replay_result =
    case occurrences of
      [literal] => located_result name theorem literal
    | _ =>
        let
          val clause = SmtClause.from_literals
            (List.map #term occurrences) theorem
          val provenance = if null occurrences then AtomicProvenance
            else ApplicationProvenance ("or", List.map #provenance occurrences)
        in
          {thm = theorem,
           located = {term = Thm.concl theorem, provenance = provenance},
           clause = SOME clause}
        end

  type state = {
    asserted_hyps : Term.term HOLset.set,
    scope_hyps : located_term list,
    (* Only whole native proof checks retain purification obligations. *)
    private_const_hyps : Term.term HOLset.set ref option,
    (* Retained for shared canonicalization: TASK_12 consumes these exact
       per-translation emitted-definition records. *)
    translation_definitions : SmtLib.emitted_definition list,
    (* The theorem and its exact occurrence provenance are installed as one
       live entry.  Reusing an id therefore replaces both synchronously. *)
    steps : (string, replayed_step) Redblackmap.dict,
    (* The read side is intentional: CPC commonly repeats normalized facts. *)
    thm_cache : cached_theorem Net.net,
    cache_stats : cache_stats
  }

  fun initial_state definitions asserted_hyps : state = {
    asserted_hyps = HOLset.addList (Term.empty_tmset, asserted_hyps),
    scope_hyps = [],
    private_const_hyps = NONE,
    translation_definitions = definitions,
    steps = Redblackmap.mkDict String.compare,
    thm_cache = Net.empty,
    cache_stats = new_cache_stats ()
  }

  fun is_private_const tm =
    Term.is_var tm andalso
    String.isPrefix "@cpc.const." (Lib.fst (Term.dest_var tm))

  fun has_private_const tm =
    Option.isSome (HOLset.find is_private_const
      (SmtReplayImport.FVL_dag [tm] Term.empty_tmset))

  fun cache_thm state thm =
    if not (HOLset.isEmpty (Thm.hypset thm)) then
      (profile_event "CPC(cache:insert_not_cacheable)";
       state)
    else
      let
        val stats = #cache_stats state
        val reset = !(#cardinality stats) >= max_cached_theorem_entries
        val thm_cache = if reset then Net.empty else #thm_cache state
        val conclusion = Thm.concl thm
        (* Admit the native tree before the DAG counter can open a binder. *)
        fun insert () =
          if cacheable_conclusion conclusion then
            SOME (Net.insert (conclusion, {thm = thm}) thm_cache)
          else NONE
      in
      case Library.optional_fastpath "CPC theorem cache" conclusion insert () of
        NONE =>
        (profile_event "CPC(cache:insert_budget_refused)";
         state)
      | SOME NONE =>
        (profile_event "CPC(cache:insert_not_cacheable)";
         state)
      | SOME (SOME thm_cache) => let
          val () = if reset then profile_event "CPC(cache:reset)" else ()
          val cardinality = if reset then 1 else !(#cardinality stats) + 1
          val () = #cardinality stats := cardinality
          val () = #peak_cardinality stats :=
            Int.max (!(#peak_cardinality stats), cardinality)
          val () = profile_event "CPC(cache:insert)"
        in {
          asserted_hyps = #asserted_hyps state,
          scope_hyps = #scope_hyps state,
          private_const_hyps = #private_const_hyps state,
          translation_definitions = #translation_definitions state,
          steps = #steps state,
          thm_cache = thm_cache,
          cache_stats = stats
        } end
      end

  fun cache_step state id rule_name (result : replay_result) =
  let
    val stats = #cache_stats state
    val () = #step_cardinality stats := !(#step_cardinality stats) + 1
    val theorem = result_theorem result
    val located = result_located result
    (* Retain source boundaries when the checked term cannot recover them:
       compaction can erase an OR operand list inside another application. *)
    val provenance =
      case #provenance located of
        AtomicProvenance => AtomicProvenance
      | full =>
          if needs_provenance (#term located) then full
          else compact_live_provenance full
    val result = {thm = theorem,
      located = {term = #term located, provenance = provenance},
      clause = #clause result}
  in {
    asserted_hyps = #asserted_hyps state,
    scope_hyps = #scope_hyps state,
    private_const_hyps = #private_const_hyps state,
    translation_definitions = #translation_definitions state,
    steps = Redblackmap.insert (#steps state, id,
      replayed_step rule_name result),
    thm_cache = #thm_cache state,
    cache_stats = stats
  } end

  fun remove_step state id =
    case Redblackmap.peek (#steps state, id) of
      NONE => state
    | SOME _ =>
        let
          val steps = Lib.fst (Redblackmap.remove (#steps state, id))
        in {
          asserted_hyps = #asserted_hyps state,
          scope_hyps = #scope_hyps state,
          private_const_hyps = #private_const_hyps state,
          translation_definitions = #translation_definitions state,
          steps = steps,
          thm_cache = #thm_cache state,
          cache_stats = #cache_stats state
        } end

  fun assert_hyp state tm = {
    asserted_hyps = HOLset.add (#asserted_hyps state, tm),
    scope_hyps = #scope_hyps state,
    private_const_hyps = #private_const_hyps state,
    translation_definitions = #translation_definitions state,
    steps = #steps state,
    thm_cache = #thm_cache state,
    cache_stats = #cache_stats state
  }

  fun scoped_hypotheses (state : state) = List.map #term (#scope_hyps state)

  fun push_scope_hyp state located = {
    asserted_hyps = #asserted_hyps state,
    scope_hyps = located :: #scope_hyps state,
    private_const_hyps = #private_const_hyps state,
    translation_definitions = #translation_definitions state,
    steps = #steps state,
    thm_cache = #thm_cache state,
    cache_stats = #cache_stats state
  }

  fun pop_scope_hyp state =
    case #scope_hyps state of
      tm :: rest => (tm, {
        asserted_hyps = #asserted_hyps state,
        scope_hyps = rest,
        private_const_hyps = #private_const_hyps state,
        translation_definitions = #translation_definitions state,
        steps = #steps state,
        thm_cache = #thm_cache state,
        cache_stats = #cache_stats state
      })
    | [] => raise ERR "scope" "CPC scope step has no matching assume-push"

  fun find_step what state id : replayed_step =
    Redblackmap.find (#steps state, id)
    handle Redblackmap.NotFound =>
      raise ERR what ("CPC premise step '" ^ id ^ "' was not found")

  fun theorem_cache_enabled (state : state) = #enabled (#cache_stats state)

  fun cached_thm state tm =
    if not (theorem_cache_enabled state) then
      (profile_event "CPC(cache:probe_disabled)";
       raise ERR "cached_thm" "CPC theorem cache is disabled")
    else
      let
        fun compute () =
          List.find (fn {thm} => Term.aconv (Thm.concl thm) tm)
            (Net.match tm (#thm_cache state))
        val stats = #cache_stats state
        fun commit (SOME {thm}) =
              (#hits stats := !(#hits stats) + 1;
               profile_event "CPC(cache:hit)";
               profile_event "CPC(cache:hypfree_hit)";
               thm)
          | commit NONE =
              (#misses stats := !(#misses stats) + 1;
               profile_event "CPC(cache:miss)";
               raise ERR "cached_thm" "no alpha-identical cached CPC theorem")
      in
        case Library.optional_fastpath "CPC theorem cache" tm compute () of
          NONE =>
            (profile_event "CPC(cache:probe_budget_refused)";
             raise ERR "cached_thm" "CPC theorem cache budget refused")
        | SOME outcome => profile "CPC(cache:probe)" commit outcome
      end

  fun cache_stats state =
    let val stats = #cache_stats state in {
      hits = !(#hits stats),
      misses = !(#misses stats),
      cardinality = !(#cardinality stats),
      peak_cardinality = !(#peak_cardinality stats),
      step_cardinality = !(#step_cardinality stats)
    } end

  fun profile_cardinalities state =
    let
      val stats = cache_stats state
      val peak = #peak_cardinality stats
      val steps = #step_cardinality stats
    in
      profile_event ("CPC(cache:peak=" ^ Int.toString peak ^ ")");
      profile_event ("CPC(steps:cardinality=" ^ Int.toString steps ^ ")")
    end

  fun expect_one_arg name args =
    case args of [arg] => arg
    | _ => raise ERR name "expected exactly one CPC :args term"

  fun operand_index name numeral =
    Arbnum.toInt numeral
    handle Overflow => raise ERR name "CPC operand index is out of range"

  fun expect_one_premise name prems =
    case prems of [prem] => prem
    | _ => raise ERR name "expected exactly one CPC premise"

  val reglan_equiv_tm = Term.prim_mk_const
    {Thy = "smtstring", Name = "reglan_equiv"}

  fun dest_reglan_equiv proposition =
    case boolSyntax.strip_comb proposition of
      (head, [left, right]) =>
        if Term.same_const head reglan_equiv_tm then (left, right)
        else raise ERR "dest_reglan_equiv" "not RegLan equivalence"
    | _ => raise ERR "dest_reglan_equiv" "not binary RegLan equivalence"

  fun is_reglan_equiv proposition = Lib.can dest_reglan_equiv proposition

  val replay_reglan_refl = SmtRegLanProve.refl
  val replay_reglan_sym = SmtRegLanProve.sym
  val replay_reglan_trans = SmtRegLanProve.trans
  (* Use the shared bounded prover even for explicitly named conclusions. *)
  fun replay_reglan_cong target prems =
    SmtRegLanProve.congruence prems target
    handle Feedback.HOL_ERR _ => raise ERR "cong"
      "no respectful RegLan congruence law matches the conclusion and premises"

  fun replay_reglan_cong_from_source source prems =
    let
      val (left, right) = dest_reglan_equiv source
      val same = SmtRegLanProve.new_operand_equality ()
      val (left_premise, right_premise) =
        case prems of
          [left_premise, right_premise] =>
            (left_premise, right_premise)
        | _ => raise ERR "cong"
            "RegLan relation congruence expects two operand premises"
      fun orient operand premise =
        let val (first, last) = dest_reglan_equiv (Thm.concl premise) in
          if same (first, operand) then (premise, last)
          else if same (last, operand) then
            (replay_reglan_sym premise, first)
          else raise ERR "cong"
            "RegLan congruence premise does not start at its source operand"
        end
      val (left_premise, left') = orient left left_premise
      val (right_premise, right') = orient right right_premise
      val target = boolSyntax.mk_eq
        (source, SmtRegLanProve.mk_equiv (left', right'))
    in
      replay_reglan_cong target [left_premise, right_premise]
    end

  (* Omitted-conclusion CONG/NARY_CONG steps name the source application in
     :args.  Infer the other endpoint only for constructors proved respectful
     of language equivalence, consuming every supplied premise exactly once.
     Unchanged operands receive reflexivity; an unrelated premise is a loud
     failure rather than evidence for an opaque RegLan context. *)
  fun replay_reglan_producer_cong_from_source source prems =
    let
      val remaining = ref prems
      val same = SmtRegLanProve.new_operand_equality ()
      fun take orient operand fallback =
        let
          fun search skipped [] = (fallback operand, operand)
            | search skipped (premise :: rest) =
                (case Lib.total (orient operand) premise of
                   SOME result =>
                     (remaining := List.revAppend (skipped, rest); result)
                 | NONE => search (premise :: skipped) rest)
        in
          search [] (!remaining)
        end
      fun orient_reglan operand premise =
        let
          val (left, right) = dest_reglan_equiv (Thm.concl premise)
        in
          if same (left, operand) then (premise, right)
          else if same (right, operand) then
            (replay_reglan_sym premise, left)
          else raise ERR "cong"
            "RegLan premise does not rewrite this constructor operand"
        end
      fun orient_equality operand premise =
        let
          val (left, right) = boolSyntax.dest_eq (Thm.concl premise)
        in
          if same (left, operand) then (premise, right)
          else if same (right, operand) then (Thm.SYM premise, left)
          else raise ERR "cong"
            "equality premise does not rewrite this constructor operand"
        end
      fun reglan_operand operand =
        take orient_reglan operand replay_reglan_refl
      fun equality_operand operand =
        take orient_equality operand Thm.REFL
      fun require_consumed () =
        if List.null (!remaining) then ()
        else raise ERR "cong"
          "RegLan constructor congruence has an unrelated premise"
      fun named thy name head =
        case Lib.total Term.dest_thy_const head of
          SOME {Thy, Name, ...} => Thy = thy andalso Name = name
        | NONE => false
      fun semantic_target destination oriented =
        let
          val _ = require_consumed ()
          val target = Term.list_mk_comb
            (reglan_equiv_tm, [source, destination])
        in
          replay_reglan_cong target oriented
        end
      val (head, operands) = boolSyntax.strip_comb source
      fun unary make =
        case operands of
          [regex] =>
            let val (premise, regex') = reglan_operand regex
            in semantic_target (make regex') [premise] end
        | _ => raise ERR "cong" "RegLan unary constructor has wrong arity"
      fun binary make =
        case operands of
          [left, right] =>
            let
              val (left_premise, left') = reglan_operand left
              val (right_premise, right') = reglan_operand right
            in
              semantic_target (make left' right') [left_premise, right_premise]
            end
        | _ => raise ERR "cong" "RegLan binary constructor has wrong arity"
      fun rebuild operator arguments = Term.list_mk_comb (operator, arguments)
      fun conditional () =
        let
          val (test, yes, no) = boolSyntax.dest_cond source
          val (guard, test') = equality_operand test
          val (yes_premise, yes') = reglan_operand yes
          val (no_premise, no') = reglan_operand no
        in
          semantic_target (boolSyntax.mk_cond (test', yes', no'))
            [guard, yes_premise, no_premise]
        end
    in
      if boolSyntax.is_cond source then conditional ()
      else if named "smtstring" "reglan_star" head orelse
              named "smtstring" "reglan_comp" head orelse
              named "smtstring" "reglan_plus" head orelse
              named "smtstring" "reglan_opt" head then
        unary (fn regex => rebuild head [regex])
      else if named "smtstring" "reglan_concat" head orelse
              named "smtstring" "reglan_union" head orelse
              named "smtstring" "reglan_inter" head orelse
              named "smtstring" "reglan_diff" head then
        binary (fn left => fn right => rebuild head [left, right])
      else
        raise ERR "cong"
          "semantic RegLan premise occurs under an opaque producer"
    end

  fun replay_reglan_consumer_cong_from_source source prems =
    let
      val (head, operands) = boolSyntax.strip_comb source
      val _ =
        (case Lib.total Term.dest_thy_const head of
           SOME {Thy = "smtstring", Name = "smt_in_re", ...} => ()
         | _ => raise ERR "cong"
             "semantic RegLan premise occurs under an opaque function")
      val (string, regex) =
        case operands of
          [string, regex] => (string, regex)
        | _ => raise ERR "cong" "smt_in_re has wrong arity"
      val (string_premise, regex_premise) =
        case prems of
          [string_premise, regex_premise] =>
            (string_premise, regex_premise)
        | _ => raise ERR "cong"
            "smt_in_re congruence expects two operand premises"
      val same = SmtRegLanProve.new_operand_equality ()
      fun orient operand dest symmetric premise =
        let val (first, last) = dest (Thm.concl premise) in
          if same (first, operand) then (premise, last)
          else if same (last, operand) then (symmetric premise, first)
          else raise ERR "cong"
            "membership congruence premise has a different source operand"
        end
      val (string_premise, string_destination) =
        orient string boolSyntax.dest_eq Thm.SYM string_premise
      val (regex_premise, regex_destination) =
        orient regex dest_reglan_equiv replay_reglan_sym regex_premise
      val target = boolSyntax.mk_eq
        (source, Term.list_mk_comb
          (head, [string_destination, regex_destination]))
    in
      replay_reglan_cong target [string_premise, regex_premise]
    end

  fun replay_refl args =
    let val argument = expect_one_arg "refl" args in
      if Type.compare (Term.type_of argument, reglan_ty) = EQUAL then
        replay_reglan_refl argument
      else Thm.REFL argument
    end

  fun replay_eq_refl args =
    Drule.EQT_INTRO (Thm.REFL (expect_one_arg "eq-refl" args))

  fun replay_instantiate args prems =
    let
      val premise = expect_one_premise "instantiate" prems
      fun atomic term = Term.is_var term orelse Term.is_const term
      fun ordinary earlier =
        if List.all atomic earlier then Drule.SPECL args premise
        else
          let val variables = List.map (Term.genvar o Term.type_of) args in
            Thm.INST (ListPair.mapEq (fn (redex, residue) =>
                {redex = redex, residue = residue}) (variables, args))
              (Drule.SPECL variables premise)
          end
    in
      case List.rev args of
        [] => premise
      | _ :: earlier =>
          if CPC_ProofParser.contains_compact (Thm.concl premise) orelse
             List.exists CPC_ProofParser.contains_compact args then
            CPC_ProofParser.specialize_cpc args premise
          else CPC_ProofParser.finish_ordinary_specialization
            args premise (ordinary earlier)
    end

  (* Move the source body through the same universal specialization as the
     theorem. Bound variables in an unopened inner block shadow bindings.
     Memoize shared occurrence pairs within each lexical environment. *)
  fun specialized_provenance arguments (source : located_term) =
    let
      val unavailable = UnavailableProvenance
        "instantiate lacks matching source occurrences"
      val empty = Redblackmap.mkDict Term.compare
      fun dest_binary tm = case boolSyntax.strip_comb tm of
          (_, [left, right]) => (left, right)
        | _ => raise ERR "instantiate" "expected a binary application"
      fun split_left count tm =
        let
          fun walk n term rest =
            if n <= 1 then term :: rest
            else
              let val (left, right) = dest_binary term in
                walk (n - 1) left (right :: rest)
              end
        in walk count tm [] end
      fun transport bindings =
        let
          val memo = SmtPointerTable.new
            {hint = SmtReplayImport.pointer_code 8, initial = 7, plateau = 4093}
          fun visit term provenance =
            let
              val entries = Option.getOpt
                (SmtPointerTable.lookup memo term, [])
            in
              case List.find (fn (saved, _) =>
                  Portable.pointer_eq (provenance, saved)) entries of
                SOME (_, result) => result
              | NONE =>
                  let val result = carry term provenance in
                    SmtPointerTable.insert memo term
                      ((provenance, result) :: entries);
                    result
                  end
            end
          and children terms occurrences =
            ListPair.mapEq (fn (term, source) => visit term source)
              (terms, occurrences)
          and under term size body keep =
            let val {variables, body = opened, ...} =
              CPC_ProofParser.binder_view term
            in
              if List.length variables <> size then unavailable
              else
                let val local_bindings = List.foldl
                  (fn (var, current) => #1 (Redblackmap.remove (current, var))
                    handle Redblackmap.NotFound => current)
                  bindings variables
                in keep (transport local_bindings opened body) end
            end
          and carry term provenance =
            if Term.is_var term then
              Option.getOpt (Redblackmap.peek (bindings, term), provenance)
            else
              case provenance of
                ApplicationProvenance (head, operands) =>
                  (let
                    val arity = List.length operands
                    val terms = case head of
                        "or" => split_right boolSyntax.dest_disj arity term
                      | "=>" => split_right boolSyntax.dest_imp arity term
                      | "xor" => split_left arity term
                      | _ => #2 (boolSyntax.strip_comb term)
                  in ApplicationProvenance (head, children terms operands) end
                  handle ListPair.UnequalLengths => unavailable)
              | ConjunctionProvenance (kind, operands) =>
                  ConjunctionProvenance (kind, children
                    (split_right boolSyntax.dest_conj (List.length operands)
                      term) operands)
              | EqualityProvenance (first, second) =>
                  let val (left, right) = boolSyntax.dest_eq term in
                    EqualityProvenance (visit left first, visit right second)
                  end
              | BinderBlockProvenance (head, size, body) =>
                  under term size body (fn packed =>
                    BinderBlockProvenance (head, size, packed))
              | BinderProvenance (head, body) =>
                  under term 1 body
                    (fn packed => BinderProvenance (head, packed))
              | _ => provenance
        in visit end
      fun consume [] bindings term provenance =
            transport bindings term provenance
        | consume arguments bindings term provenance =
            case provenance of
              BinderBlockProvenance ("forall", size, body) =>
                let
                  val {variables, body = opened, ...} =
                    CPC_ProofParser.binder_view term
                  val count = Int.min (size, List.length arguments)
                in
                  if List.length variables <> size then unavailable
                  else
                    let
                      val (used, rest) = Lib.split_after count arguments
                      val bindings = ListPair.foldlEq
                        (fn (var, arg : located_term, current) =>
                          Redblackmap.insert (current, var, #provenance arg))
                        bindings (List.take (variables, count), used)
                    in
                      if count = size then consume rest bindings opened body
                      else BinderBlockProvenance ("forall", size - count,
                        transport bindings opened body)
                    end
                end
            | _ => unavailable
    in consume arguments empty (#term source) (#provenance source)
       handle Feedback.HOL_ERR _ => unavailable
    end

  fun replay_instantiate_result opaque (arguments : located_term list)
      premise_steps =
    let
      val premise = expect_one_premise "instantiate" premise_steps
      val theorem = replay_instantiate (List.map #term arguments)
        [step_theorem premise]
    in
      if null arguments then #result premise
      else if needs_provenance (Thm.concl theorem) then
        (case specialized_provenance arguments (step_located premise) of
           UnavailableProvenance _ => opaque theorem
         | provenance => exact_result provenance theorem)
      else opaque theorem
    end

  fun conversion_equal name conv target =
    Library.conversion_equal name conv (boolSyntax.dest_eq target)

  fun beta_boundary tm =
    if CPC_ProofParser.contains_compact tm then
      Conv.QCONV CPC_ProofParser.beta_cpc tm
    else Thm.BETA_CONV tm

  fun replay_beta_reduce args =
    let
      val target = expect_one_arg "beta-reduce" args
      val (left, right) = boolSyntax.dest_eq target
      fun directed source expected =
        let
          val theorem = if CPC_ProofParser.contains_compact source then
            CPC_ProofParser.beta_cpc_depth source
          else Conv.TOP_DEPTH_CONV Thm.BETA_CONV source
          val result = boolSyntax.rhs (Thm.concl theorem)
        in Thm.TRANS theorem (CPC_ProofParser.align_cpc_binders result expected)
        end
        handle Conv.UNCHANGED => raise ERR "beta-reduce"
          "conversion made no change"
    in
      if CPC_ProofParser.contains_compact left orelse
         CPC_ProofParser.contains_compact right then
        (directed left right
         handle Feedback.HOL_ERR _ => Thm.SYM (directed right left))
      else (conversion_equal "beta-reduce" (Conv.TOP_DEPTH_CONV Thm.BETA_CONV)
        target handle Feedback.HOL_ERR error =>
          (Thm.ALPHA left right handle Feedback.HOL_ERR _ =>
            raise Feedback.HOL_ERR error))
    end

  fun replay_lambda_elim args =
    let
      (* Contract the leading binders, preserving redexes in the function
         being returned: CPC does not normalize its arguments here. *)
      fun leading_eta_conv tm =
        if Term.is_abs tm then
          Conv.THENC (Conv.ABS_CONV leading_eta_conv,
            Conv.TRY_CONV Drule.ETA_CONV) tm
        else Thm.REFL tm
    in
      conversion_equal "lambda-elim" leading_eta_conv
        (expect_one_arg "lambda-elim" args)
    end

  fun is_reflexive_equality theorem =
    case Lib.total dest_reglan_equiv (Thm.concl theorem) of
      SOME (left, right) => Term.aconv left right
    | NONE =>
        (case Lib.total boolSyntax.dest_eq (Thm.concl theorem) of
           SOME (left, right) => Term.aconv left right
         | NONE => false)

  fun expose_true_equality premise =
    let
      val (left, right) = boolSyntax.dest_eq (Thm.concl premise)
    in
      if Term.aconv left boolSyntax.T then
        Thm.EQ_MP premise boolTheory.TRUTH
      else if Term.aconv right boolSyntax.T then
        Thm.EQ_MP (Thm.SYM premise) boolTheory.TRUTH
      else premise
    end
    handle Feedback.HOL_ERR _ => premise

  (* Discharge [prems] against a theory prover by proving the implication
     they guard, then eliminating them. *)
  fun prove_from_prems prove prems target =
    Drule.LIST_MP prems
      (prove (boolSyntax.list_mk_imp (List.map Thm.concl prems, target)))

  fun canonical_term target =
    boolSyntax.rhs (Thm.concl (SmtReplayCanon.cpc_canon_conv target))

  fun canonical_premises prems =
    List.map SmtReplayCanon.cpc_canon_rule prems

  (* Neutral arithmetic identities.  PURE_REWRITE_CONV builds its net when
     applied to the theorem list, so these nets are built once at load. *)
  (* cvc5 alternates between these definitionally equal integer spellings
     inside congruence sources and equality endpoints.  Keep one recursive,
     kernel-checked view so both terms follow the same semantic route. *)
  val cpc_integer_spelling_conv = Conv.QCONV
    (Rewrite.PURE_REWRITE_CONV
      [Conv.GSYM integerTheory.INT_NEG_LMUL,
       integerTheory.INT_MUL_LID,
       integerTheory.INT_LT_LE1,
       integerTheory.INT_GE,
       integerTheory.INT_ADD_LID,
       (* CPC rules may expose HOL's Euclidean operators after the
          translation-derived totalization identity has been consumed.
          These are representation aliases, not emitted constants. *)
       integerTheory.EDIV_DEF,
       integerTheory.EMOD_DEF])

  fun compose_normal_form_conv first second tm =
    let
      val canonical = first tm
      val canonical_tm = boolSyntax.rhs (Thm.concl canonical)
      val normalized = second canonical_tm
    in
      Thm.TRANS canonical normalized
    end

  (* The only definition identities in the strong canonicalizer come from
     this proof's emitted-symbol records.  Build the rewrite net from that
     closed table, and record consumption only when one of its definitions
     actually changes the term. *)
  fun strong_cpc_canon_conv definitions =
    let
      val definition_identities =
        List.map SmtLib.emitted_definition_theorem definitions
      val definition_heads =
        List.map SmtLib.emitted_definition_head definitions
      val definition_conv =
        Rewrite.PURE_REWRITE_CONV definition_identities
      fun is_enabled head =
        List.exists (Term.same_const head) definition_heads
      fun contains_head head term =
        Lib.can (HolKernel.find_term (fn candidate =>
          Term.is_const candidate andalso
          Term.same_const candidate head)) term
      fun count_head head term =
        List.length (HolKernel.find_terms (fn candidate =>
          Term.is_const candidate andalso
          Term.same_const candidate head) term)
      fun unkeyed_heads term = List.mapPartial
        (fn ({replay_head, ...} : SmtLib.emitted_definition_spec) =>
          if not (is_enabled replay_head) andalso
             contains_head replay_head term then
            SOME (replay_head, count_head replay_head term)
          else NONE)
        (SmtLib.all_emitted_definition_specs ())
      fun require_unkeyed_heads_preserved heads term =
        if List.all (fn (head, count) => count_head head term = count)
            heads then ()
        else raise ERR "strong_cpc_canon_conv"
          "conversion changed an un-emitted replay head"
      fun unfold_emitted_definition current =
        let
          val theorem = definition_conv current
          val normalized = boolSyntax.rhs (Thm.concl theorem)
          val _ = not (Term.aconv current normalized) orelse
            raise Conv.UNCHANGED
          val () = profile_event "CPC(canon:translator-definition)"
        in theorem end
      fun finish current =
        if not (SmtReplayImport.has_free_variables_dag current) then
          bossLib.SIMP_CONV (bossLib.srw_ss ())
            [HolSmtTheory.smt_rdiv_eq_div,
             intrealTheory.INT_FLOOR] current
        else bossLib.SIMP_CONV (bossLib.srw_ss ()) [] current
      fun arithmetic_decision current =
        let
          val normalization =
            SmtReplayCanon.arith_poly_norm_conversion current
          val normalized = boolSyntax.rhs (Thm.concl normalization)
          val decision =
            Drule.EQT_INTRO
              (simpLib.SIMP_PROVE (bossLib.srw_ss ())
                [] normalized)
            handle Feedback.HOL_ERR _ =>
              Drule.EQF_INTRO
                (simpLib.SIMP_PROVE (bossLib.srw_ss ())
                  []
                  (boolSyntax.mk_neg normalized))
        in
          Thm.TRANS normalization decision
        end
        handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
             | Conv.UNCHANGED => raise Conv.UNCHANGED
      fun convert tm =
        let
          (* A CPC rule may introduce an auxiliary total operator (notably
             div_total in mod_total bounds) that the original translation
             did not emit.  Without the matching record, canonicalization
             must preserve its exact occurrence count. *)
          val unkeyed = unkeyed_heads tm
          (* This is a canonicalizer, so an already-canonical term is a
             successful reflexive result. *)
          val theorem = Conv.QCONV (SmtReplayCanon.compose
              [unfold_emitted_definition,
               SmtReplayCanon.cpc_operand_canon_conv,
               cpc_integer_spelling_conv,
               wordsLib.WORD_LOGIC_CONV,
               finish, arithmetic_decision]) tm
          val normalized = boolSyntax.rhs (Thm.concl theorem)
          val () = require_unkeyed_heads_preserved unkeyed normalized
        in
          theorem
        end
    in
      convert
    end

  (* Canonicalization can discharge a premise completely.  Such a proof is
     logically neutral in the surrounding chain, but its hypotheses must
     still contribute to the result; a kernel conjunction projection carries
     them without depending on the premise's solver-specific spelling. *)
  fun retain_support kept support = Thm.CONJUNCT1 (Thm.CONJ kept support)

  fun retain_all theorem supports =
    List.foldl (fn (support, kept) => retain_support kept support)
      theorem supports

  fun is_reflexive_boolean_equality theorem =
    case Lib.total boolSyntax.dest_eq (Thm.concl theorem) of
      SOME (left, right) =>
        Type.compare (Term.type_of left, Type.bool) = EQUAL andalso
        Term.aconv left right
    | NONE => false

  (* cvc5's trans: the premises t1 = t2, t2 = t3, ... in this order *)
  fun replay_trans prems =
    case prems of
      [] => raise ERR "trans" "expected CPC equality premises"
    | first :: rest =>
        if is_reglan_equiv (Thm.concl first) then
          List.foldl (fn (next, accumulated) =>
            replay_reglan_trans accumulated next) first rest
        else if boolSyntax.is_eq (Thm.concl first) then
          List.foldl (fn (next, accumulated) =>
            Thm.TRANS accumulated next
            handle Feedback.HOL_ERR _ => raise ERR "trans"
              ("CPC equality premises do not compose; first=" ^
               Library.thm_to_string accumulated ^ "; next=" ^
               Library.thm_to_string next)) first rest
        else raise ERR "trans" "expected an equality as the first premise"

  fun equality_endpoint side provenance =
    case provenance of
      EqualityProvenance (left, right) => if side = 0 then left else right
    | UnavailableProvenance reason => UnavailableProvenance
        ("trans equality endpoint unavailable: " ^ reason)
    | AmbiguousProvenance reason => AmbiguousProvenance
        ("trans equality endpoint ambiguous: " ^ reason)
    | _ => UnavailableProvenance
        "trans premise lacks equality occurrence provenance"

  (* cvc5's eq_resolve: the premises F and F = G, in this order *)
  fun replay_eq_resolve prems =
    case prems of
      [proposition, equality] =>
        (Thm.EQ_MP equality proposition
         handle Feedback.HOL_ERR _ => raise ERR "eq_resolve"
           ("the premise is not the left side of the equation; premise=" ^
            Library.term_to_string (Thm.concl proposition) ^ "; equation=" ^
            Library.term_to_string (Thm.concl equality)))
    | _ => raise ERR "eq_resolve" "expected two CPC premises"

  fun eq_resolve_result_provenance provenance =
    case provenance of
      ConjunctionProvenance (_, operands) =>
        ConjunctionProvenance (EqResolveConjunction, operands)
    | other => other

  fun equality_side_provenance side provenance =
    case provenance of
      EqualityProvenance (left, right) =>
        eq_resolve_result_provenance
          (if side = 0 then left else right)
    | UnavailableProvenance reason => UnavailableProvenance
        ("eq_resolve equality-side provenance unavailable: " ^ reason)
    | AmbiguousProvenance reason => AmbiguousProvenance
        ("eq_resolve equality-side provenance ambiguous: " ^ reason)
    | _ => UnavailableProvenance
        "eq_resolve premise lacks equality occurrence provenance"

  (* The result is the right side of the equation, so its provenance is
     that side's.  Where the equation is reflexive the first premise is the
     result, with its own provenance. *)
  fun replay_eq_resolve_with_provenance
      ([left_step, right_step] : replayed_step list) =
    let
      val left = step_theorem left_step
      val right = step_theorem right_step
      val theorem = replay_eq_resolve [left, right]
      fun occurrence_reflexive step =
        case step_provenance step of
          EqualityProvenance (left, right) => left = right
        | _ => true
    in
      (theorem,
       if is_reflexive_boolean_equality right andalso
          occurrence_reflexive right_step then step_provenance left_step
       else equality_side_provenance 1 (step_provenance right_step))
    end
    | replay_eq_resolve_with_provenance _ =
        raise ERR "eq_resolve" "expected two CPC premises"

  (* |- ~reglan_equiv s r ==> ~reglan_equiv r s, for Library.law_specl:
     MATCH_MP would walk the operands for their free variables. *)
  val reglan_disequality_sym_law =
    let
      val law = Drule.CONTRAPOS smtstringTheory.reglan_equiv_sym
      val (s, r) = dest_reglan_equiv
        (boolSyntax.dest_neg (#1 (boolSyntax.dest_imp (Thm.concl law))))
    in
      ([s, r], law)
    end

  (* cvc5's SYMM rule also preserves the negation of an equality.  HOL's
     Thm.SYM covers the equality form directly; derive the disequality form
     from the same premise rather than treating it as a trusted rewrite. *)
  fun replay_symm prems =
    let
      val premise = expect_one_premise "symm" prems
    in
      if is_reglan_equiv (Thm.concl premise) then
        replay_reglan_sym premise
      else case Lib.total boolSyntax.dest_neg (Thm.concl premise) of
        SOME relation =>
          (case Lib.total dest_reglan_equiv relation of
             SOME (left, right) => Thm.MP (Library.law_specl
               reglan_disequality_sym_law [left, right]) premise
           | NONE => Conv.CONV_RULE (Conv.RAND_CONV Conv.SYM_CONV) premise)
      | NONE => Thm.SYM premise
    end

  fun replay_symm_result ([premise_step] : replayed_step list) =
    let
      val premise = step_theorem premise_step
    in
      (let
         val theorem = Thm.SYM premise
         val provenance =
           case step_provenance premise_step of
             EqualityProvenance (left, right) =>
               EqualityProvenance (right, left)
           | UnavailableProvenance reason => UnavailableProvenance
               ("symm equality endpoints unavailable: " ^ reason)
           | AmbiguousProvenance reason => AmbiguousProvenance
               ("symm equality endpoints ambiguous: " ^ reason)
           | _ => UnavailableProvenance
               "symm premise lacks equality occurrence provenance"
       in
         exact_result provenance theorem
       end
       handle Feedback.HOL_ERR _ => unavailable_result
         "symm used disequality reconstruction without equality endpoints"
         (replay_symm [premise]))
    end
    | replay_symm_result _ =
        raise ERR "symm" "expected exactly one CPC premise"

  (* F from |- X and |- ~(X = T): an exposed premise against its negated
     truth equation *)
  fun true_contradiction positive negative =
    let val negation = Thm.concl negative in
      if boolSyntax.is_neg negation andalso
         boolSyntax.is_eq (boolSyntax.dest_neg negation) andalso
         Term.aconv (boolSyntax.rhs (boolSyntax.dest_neg negation))
           boolSyntax.T andalso
         Term.aconv (boolSyntax.lhs (boolSyntax.dest_neg negation))
           (Thm.concl positive)
      then SOME (Thm.MP (Thm.NOT_ELIM negative) (Drule.EQT_INTRO positive))
      else NONE
    end

  fun replay_contra prems =
    case prems of
      [left, right] =>
        if Term.aconv (Thm.concl left) boolSyntax.F then left
        else if Term.aconv (Thm.concl right) boolSyntax.F then right
        else
          (case true_contradiction left right of
             SOME theorem => theorem
           | NONE =>
               case true_contradiction right left of
                 SOME theorem => theorem
               | NONE => Library.gen_contradiction (Thm.CONJ left right))
    | _ => raise ERR "contra" "expected a proposition and its negation"
  fun replay_false_intro prems =
    Drule.EQF_INTRO (expect_one_premise "false_intro" prems)

  fun replay_false_elim prems =
    Drule.EQF_ELIM (expect_one_premise "false_elim" prems)

  fun replay_true_elim prems =
    let
      val premise = expect_one_premise "true_elim" prems
      val conclusion = Thm.concl premise
      (* A conclusion-less CPC TRANS can preserve a Boolean normal form at
         an endpoint, rather than the literal [true] named by CVC's internal
         term.  Reconstruct its truth structurally.  This is deliberately
         not a general simplifier: normal-form connectives are rebuilt by
         kernel inferences and leaves must be reflexive equalities. *)
      fun normal_form_prover budget =
        let
          val unbudgeted = budget = SmtResource.Unbudgeted
          val memo = SmtPointerTable.new
            {hint = SmtReplayImport.pointer_code 4, initial = 7,
             plateau = 4093}
          (* Keep the source shell for the caller's kernel checks. *)
          fun align term theorem =
            let val actual = Thm.concl theorem in
              if Portable.pointer_eq (actual,term) then theorem
              else Thm.EQ_MP (Thm.ALPHA actual term) theorem
            end
          (* Large normal forms may have many cheap reflexive leaves.
             Skip the cache only when neither operand needs comparison. *)
          fun prove term =
            if unbudgeted then
              case Lib.total boolSyntax.dest_eq term of
                SOME (left, right) =>
                  if Portable.pointer_eq (left,right) andalso
                     Type.compare (Term.type_of left, Type.bool) <> EQUAL
                  then align term (Thm.REFL left)
                  else memoized term
              | NONE => memoized term
            else memoized term
          (* A shared disjunct can also fail at several occurrences. Cache
             only the checked result or the ordinary HOL refusal. *)
          and memoized term =
            case SmtPointerTable.lookup memo term of
              SOME result => Exn.release result
            | NONE =>
                let
                  val result = Exn.Res (align term (derive term))
                    handle error as Feedback.HOL_ERR _ => Exn.Exn error
                  val _ = SmtPointerTable.insert memo term result
                in Exn.release result end
          and derive term =
            if Term.aconv term boolSyntax.T then boolTheory.TRUTH
            else
              case Lib.total boolSyntax.dest_conj term of
                SOME (left, right) => Thm.CONJ (prove left) (prove right)
              | NONE =>
                  (case Lib.total boolSyntax.dest_disj term of
                     SOME (left, right) =>
                       (Thm.DISJ1 (prove left) right
                        handle Feedback.HOL_ERR _ =>
                          Thm.DISJ2 left (prove right))
                   | NONE =>
                       (case Lib.total boolSyntax.dest_imp term of
                          SOME (left, right) => Thm.DISCH left (prove right)
                        | NONE =>
                            let val (left, right) = boolSyntax.dest_eq term in
                              if Term.aconv left right then Thm.REFL left
                              else if Type.compare
                                  (Term.type_of left, Type.bool) = EQUAL then
                                Thm.TRANS (Drule.EQT_INTRO (prove left))
                                  (Thm.SYM
                                    (Drule.EQT_INTRO (prove right)))
                              else raise ERR "true_elim"
                                "Boolean normal form has a non-reflexive leaf"
                            end))
        in prove end

      fun prove_true_normal_form SmtResource.Budgeted term =
            let val limit = SmtResource.max_skeleton_replay_dag_nodes in
              if SmtResource.dag_nodes_up_to limit term > limit then NONE
              else SmtResource.try_resource_step_time "Skeleton"
                "cpc-true-elim-normalization"
                (normal_form_prover SmtResource.Budgeted) term
            end
        | prove_true_normal_form SmtResource.Unbudgeted term =
            SOME (normal_form_prover SmtResource.Unbudgeted term)
    in
      if Term.aconv conclusion boolSyntax.T then premise
      else
        let val (left, right) = boolSyntax.dest_eq conclusion in
          (* CPC [true_elim] removes either orientation of an equality with
             truth.  HOL's [EQT_ELIM] has one orientation, so normalize the
             checked equality first rather than relying on certificate
             orientation. *)
          if Term.aconv right boolSyntax.T then Drule.EQT_ELIM premise
          else if Term.aconv left boolSyntax.T then
            Drule.EQT_ELIM (Thm.SYM premise)
          else
            (* Try both orientations with their original guards before
               retrying either beyond a guard. *)
            SmtResource.budget_ladder
              (fn budget => Option.map (Thm.EQ_MP (Thm.SYM premise))
                (prove_true_normal_form budget right))
              [fn budget => Option.map (Thm.EQ_MP premise)
                (prove_true_normal_form budget left)]
        end
    end

  fun replay_true_elim_result ([premise_step] : replayed_step list) =
    let
      val premise = step_theorem premise_step
      val theorem = replay_true_elim [premise]
      val provenance =
        if Term.aconv (Thm.concl premise) boolSyntax.T then
          step_provenance premise_step
        else
          let
            val (left, right) = boolSyntax.dest_eq (Thm.concl premise)
            val result = Thm.concl theorem
          in
            case step_provenance premise_step of
              EqualityProvenance (left_provenance, right_provenance) =>
                if Term.aconv left boolSyntax.T andalso
                   Term.aconv right result then right_provenance
                else if Term.aconv right boolSyntax.T andalso
                        Term.aconv left result then left_provenance
                else UnavailableProvenance
                  "true_elim equality sides do not identify its result"
            | provenance => provenance
          end
          handle Feedback.HOL_ERR _ => UnavailableProvenance
            "true_elim premise lacks equality occurrence provenance"
    in exact_result provenance theorem end
    | replay_true_elim_result _ =
        raise ERR "true_elim" "expected exactly one CPC premise"

  fun replay_true_intro prems =
    Drule.EQT_INTRO (expect_one_premise "true_intro" prems)

  fun replay_evaluate args =
    SmtReplayCanon.ground_evaluate_conv (expect_one_arg "evaluate" args)

  fun conjunction_source_name ParsedConjunction = "parsed"
    | conjunction_source_name RecoveredConjunction = "recovered"
    | conjunction_source_name AndIntroConjunction = "and_intro"
    | conjunction_source_name ProcessScopeConjunction = "process_scope"
    | conjunction_source_name ArithReductionConjunction =
        "arith_reduction"
    | conjunction_source_name EqResolveConjunction = "eq_resolve"
    | conjunction_source_name CongruenceConjunction = "congruence"

  fun replay_and_elim args (premise_step : replayed_step) =
    let
      val premise = step_theorem premise_step
      val conjunction = Thm.concl premise
      val provenance = step_provenance premise_step
      val index_term = expect_one_arg "and_elim" args
      val index = operand_index "and_elim"
        (numSyntax.dest_numeral (intSyntax.dest_injected index_term))
      val _ = boolSyntax.is_conj conjunction orelse raise ERR "and_elim"
        ("CPC and_elim premise is no conjunction: " ^
         Library.term_to_string conjunction)
      fun nth items =
        List.nth (items, index)
        handle Subscript => raise ERR "and_elim"
          ("CPC conjunction index " ^ Int.toString index ^
           " is outside the premise " ^ Library.term_to_string conjunction)
      val conjunct = nth (connective_operands
        {term = conjunction, provenance = provenance})
      val theorem = Library.conj_elim (premise, conjunct)
      val conjunct_provenance =
        case provenance of
          ConjunctionProvenance (source, operands) =>
            (profile_event ("CPC(and_elim:provenance/" ^
               conjunction_source_name source ^ ")");
             nth operands)
        | _ =>
            (profile_event "CPC(and_elim:recovered)";
             recovered_checked_provenance
               "and_elim selected an operand after metadata compaction"
               conjunct)
    in
      (theorem, conjunct_provenance)
    end

  (* TAUT_PROVE abstracts a non-Boolean equality as one Boolean variable. *)
  fun raw_tautology prove label target =
    if boolSyntax.is_eq target andalso
       Term.type_of (boolSyntax.lhs target) <> Type.bool then
      (profile_event "CPC(raw-taut:inapplicable)";
       raise ERR "tautology" "non-Boolean equality is a propositional atom")
    else profile label prove target

  fun tautology name target =
    profile "CPC(rung:rewrite/METIS)" Tactical.TAC_PROOF
      (([], target), metisLib.METIS_TAC [])
    handle Feedback.HOL_ERR _ =>
      raw_tautology tautLib.TAUT_PROVE "CPC(rung:rewrite/TAUT)" target
    handle Feedback.HOL_ERR _ =>
      raise ERR name "could not prove the captured CPC rewrite shape"

  fun xor_tautology target =
    Tactical.TAC_PROOF (([], target),
      Tactical.THEN
        (profile "CPC(xor_tautology:simp)"
           (bossLib.SIMP_TAC (bossLib.srw_ss())
             [HolSmtTheory.xor_def]),
         profile "CPC(xor_tautology:taut)" tautLib.TAUT_TAC))

  fun tautological_consequence premise target =
    Thm.MP (tautLib.TAUT_PROVE
      (boolSyntax.mk_imp (Thm.concl premise, target))) premise

  (* The Seq RARE names have deliberately narrow, recorded schemas.  Keeping
     them out of the generic RARE ladder means an unrecognised Seq rule stays
     a named CPC obligation rather than becoming an accidental simplifier. *)
  fun replay_seq_rewrite admit name prems args =
    let
      fun prove_string target =
        List.foldl (fn (premise, proof) => Drule.PROVE_HYP premise proof)
          (SmtStringProve.string_contextual_prove
            (List.map Thm.concl prems) target) prems
      fun substr_concat_target (prefix, suffix, start, length) =
        let
          val string_ty = Term.type_of prefix
          val concat = Term.mk_thy_const {Thy = "smtstring",
            Name = "smtstr_concat", Ty = Type.--> (string_ty,
              Type.--> (string_ty, string_ty))}
          val substr = Term.mk_thy_const {Thy = "smtstring",
            Name = "smtstr_substr", Ty = Type.--> (string_ty,
              Type.--> (intSyntax.int_ty, Type.--> (intSyntax.int_ty,
                string_ty)))}
        in
          boolSyntax.mk_eq
            (Term.list_mk_comb (substr,
               [Term.list_mk_comb (concat, [prefix, suffix]), start, length]),
             Term.list_mk_comb (substr, [prefix, start, length]))
        end
    in
      case (name, args) of
        ("str-substr-concat1", [prefix, suffix, start, length]) =>
          prove_string (substr_concat_target (prefix, suffix, start, length))
      | (_, [target]) =>
          SmtSeqProve.seq_prove_with_admission admit target
      | _ => raise ERR name "expected one Seq rewrite proposition"
    end

  fun is_smtstr_type ty =
    Type.compare (ty, Type.mk_thy_type
      {Thy = "smtstring", Tyop = "smtstr", Args = []}) = EQUAL

  fun instantiate_smtstr theorem sequence =
    case List.filter (fn variable =>
        is_smtstr_type (Term.type_of variable))
      (Term.free_vars (Thm.concl theorem)) of
      [variable] => Thm.INST
        [{redex = variable, residue = sequence}] theorem
    | _ => raise ERR "instantiate_smtstr" "expected one String variable"

  fun replay_str_contains_refl admit args =
    case args of
      [sequence] =>
        if is_smtstr_type (Term.type_of sequence) then
          Drule.EQT_INTRO (instantiate_smtstr
            smtstringTheory.smtstr_contains_refl sequence)
        else
          let
            val sequence_ty = Term.type_of sequence
            val empty = listSyntax.mk_nil (listSyntax.eltype sequence)
            val contains = Term.mk_thy_const {Thy = "rich_list",
              Name = "IS_SUBLIST", Ty = Type.--> (sequence_ty,
                Type.--> (sequence_ty, Type.bool))}
            val target = Term.list_mk_comb (contains, [sequence, sequence])
            val proof = SmtSeqProve.seq_prove_with_admission admit target
          in
            Drule.EQT_INTRO proof
          end
    | _ => raise ERR "str-contains-refl" "expected one sequence argument"

  (* [~(f = g)] |- ~(f (@x. ~(f x = g x)) = g (@x. ~(f x = g x))) *)
  val ext_witness_law =
    let
      val function_type = Type.--> (Type.alpha, Type.beta)
      val f = Term.mk_var ("f", function_type)
      val g = Term.mk_var ("g", function_type)
    in
      ([f, g],
       Drule.SELECT_RULE (Conv.CONV_RULE
         (Conv.THENC
           (Conv.RAND_CONV (Conv.REWR_CONV boolTheory.FUN_EQ_THM),
            Conv.NOT_FORALL_CONV))
         (Thm.ASSUME (boolSyntax.mk_neg (boolSyntax.mk_eq (f, g))))))
    end

  fun replay_ext name prems =
    case prems of
      [premise] =>
        let
          val (left, right) = boolSyntax.dest_eq
            (boolSyntax.dest_neg (Thm.concl premise))
          val (_, range) = Type.dom_rng (Term.type_of left)
          val _ = name <> "sets_ext" orelse
            Type.compare (range, Type.bool) = EQUAL orelse
            raise ERR name "expected two Sets"
        in
          Drule.PROVE_HYP premise
            (Library.law_specl ext_witness_law [left, right])
        end
    | _ => raise ERR name "expected one disequality premise"

  (* Prove the result specified by a set rewrite's arguments. Arrays
     and sets share the same prover because a set is a HOL predicate. *)
  fun replay_sets state name prems args =
    let
      fun empty set = pred_setSyntax.mk_empty (pred_setSyntax.eltype set)
      fun singleton element = pred_setSyntax.mk_insert
        (element, pred_setSyntax.mk_empty (Term.type_of element))
      fun card set = Term.mk_comb
        (intSyntax.int_injection, pred_setSyntax.mk_card set)
      fun prove target =
        if name = "sets-card-union" orelse name = "sets-card-minus" then
          let
            val context =
              HOLset.listItems (#asserted_hyps state) @
              scoped_hypotheses state @
              List.map Thm.concl prems
            fun prove_tac context target tactic =
              Tactical.TAC_PROOF ((context, target), tactic)
            val (left, right) =
              case args of
                [left, right] => (left, right)
              | _ => raise ERR name "wrong cardinality arguments"
            val s = Term.genvar (Term.type_of left)
            val t = Term.genvar (Term.type_of right)
            val finite_sets =
              if name = "sets-card-union" then [s, t] else [s]
            val conditions = List.map pred_setSyntax.mk_finite finite_sets
            val intersection = pred_setSyntax.mk_inter (s, t)
            val bound_term = numSyntax.mk_leq
              (pred_setSyntax.mk_card intersection,
               if name = "sets-card-union" then
                 numSyntax.mk_plus
                   (pred_setSyntax.mk_card s, pred_setSyntax.mk_card t)
               else pred_setSyntax.mk_card s)
            val bound = prove_tac conditions bound_term
              (bossLib.METIS_TAC
                [pred_setTheory.CARD_INTER_LESS_EQ,
                 arithmeticTheory.LESS_EQ_ADD,
                 arithmeticTheory.LESS_EQ_TRANS])
            val equation =
              if name = "sets-card-union" then
                boolSyntax.mk_eq (card (pred_setSyntax.mk_union (s, t)),
                  intSyntax.mk_minus
                    (intSyntax.mk_plus (card s, card t), card intersection))
              else
                boolSyntax.mk_eq (card (pred_setSyntax.mk_diff (s, t)),
                  intSyntax.mk_minus (card s, card intersection))
            (* Prove before instantiating: simplification of concrete sets
               can otherwise hide CARD_DIFF_EQN and the subtraction bound. *)
            val schematic = prove_tac (Thm.concl bound :: conditions) equation
              (bossLib.ASM_SIMP_TAC (bossLib.srw_ss ())
                [pred_setTheory.CARD_UNION_EQN,
                 pred_setTheory.CARD_DIFF_EQN,
                 integerTheory.INT_OF_NUM_ADD,
                 integerTheory.INT_SUB])
            val substitution = [{redex = s, residue = left},
                                {redex = t, residue = right}]
            val instantiated = Thm.INST substitution
              (Drule.PROVE_HYP bound schematic)
            val finiteness = List.map
              (fn condition => prove_tac context
                (Term.subst substitution condition)
                (bossLib.ASM_SIMP_TAC (bossLib.srw_ss ()) [])) conditions
            val proof = List.foldl
              (fn (finite, proved) => Drule.PROVE_HYP finite proved)
              instantiated finiteness
            val proof =
              if Term.aconv (Thm.concl proof) target then proof
              else Drule.PROVE_HYP proof
                (prove_tac [Thm.concl proof] target
                  (bossLib.ASM_SIMP_TAC (bossLib.srw_ss ()) []))
          in
            List.foldl (fn (premise, proved) => Drule.PROVE_HYP premise proved)
              proof prems
          end
        else if name = "sets-eval-op" then
          (Tactical.TAC_PROOF (([], target),
             bossLib.SIMP_TAC (bossLib.srw_ss ()) [])
           handle Feedback.HOL_ERR _ => SmtArrayProve.array_steered target)
        else if SmtArrayProve.has_set_term target then
          SmtArrayProve.array_steered target
        else
          raise ERR name
            ("set rule conclusion has no native Set term: " ^
             Library.term_to_string target)
      fun omitted_target () =
        case (name, args) of
          ("sets-card-union", [left, right]) =>
            boolSyntax.mk_eq (card (pred_setSyntax.mk_union (left, right)),
              intSyntax.mk_minus
                (intSyntax.mk_plus (card left, card right),
                 card (pred_setSyntax.mk_inter (left, right))))
        | ("sets-card-minus", [left, right]) =>
            boolSyntax.mk_eq (card (pred_setSyntax.mk_diff (left, right)),
              intSyntax.mk_minus (card left,
                card (pred_setSyntax.mk_inter (left, right))))
        | ("sets-card-emp", [set, _]) =>
            boolSyntax.mk_eq (card set, intSyntax.zero_tm)
        | ("sets-card-singleton", [element]) =>
            boolSyntax.mk_eq (card (singleton element),
              intSyntax.term_of_int (Arbint.fromInt 1))
        | ("sets-choose-singleton", [element]) =>
            boolSyntax.mk_eq (pred_setSyntax.mk_choice (singleton element),
              element)
        | ("sets-eval-op", [target]) => target
        | ("sets-insert-elim", [target]) => target
        | ("sets-inter-comm", [left, right]) =>
            boolSyntax.mk_eq (pred_setSyntax.mk_inter (left, right),
              pred_setSyntax.mk_inter (right, left))
        | ("sets-inter-member", [element, left, right]) =>
            boolSyntax.mk_eq
              (pred_setSyntax.mk_in
                 (element, pred_setSyntax.mk_inter (left, right)),
               boolSyntax.mk_conj (pred_setSyntax.mk_in (element, left),
                 pred_setSyntax.mk_in (element, right)))
        | ("sets-is-empty-elim", [set, _]) =>
            let val is_empty = boolSyntax.mk_eq (set, empty set)
            in boolSyntax.mk_eq (is_empty, is_empty) end
        | ("sets-is-singleton-elim", [set]) =>
            boolSyntax.mk_eq (pred_setSyntax.mk_sing set,
              boolSyntax.mk_eq (set,
                singleton (pred_setSyntax.mk_choice set)))
        | ("sets-member-emp", [element, set, _]) =>
            boolSyntax.mk_eq (pred_setSyntax.mk_in (element, set),
              boolSyntax.F)
        | ("sets-member-singleton", [element, singleton_element]) =>
            boolSyntax.mk_eq
              (pred_setSyntax.mk_in (element, singleton singleton_element),
               boolSyntax.mk_eq (element, singleton_element))
        | ("sets-minus-member", [element, left, right]) =>
            boolSyntax.mk_eq
              (pred_setSyntax.mk_in
                 (element, pred_setSyntax.mk_diff (left, right)),
               boolSyntax.mk_conj (pred_setSyntax.mk_in (element, left),
                 boolSyntax.mk_neg (pred_setSyntax.mk_in (element, right))))
        | ("sets-minus-self", [set, _]) =>
            boolSyntax.mk_eq (pred_setSyntax.mk_diff (set, set), empty set)
        | ("sets-subset-elim", [left, right]) =>
            boolSyntax.mk_eq (pred_setSyntax.mk_subset (left, right),
              boolSyntax.mk_eq (pred_setSyntax.mk_union (left, right), right))
        | ("sets-union-comm", [left, right]) =>
            boolSyntax.mk_eq (pred_setSyntax.mk_union (left, right),
              pred_setSyntax.mk_union (right, left))
        | ("sets-union-member", [element, left, right]) =>
            boolSyntax.mk_eq
              (pred_setSyntax.mk_in
                 (element, pred_setSyntax.mk_union (left, right)),
               boolSyntax.mk_disj (pred_setSyntax.mk_in (element, left),
                 pred_setSyntax.mk_in (element, right)))
        | _ => raise ERR name
            "omitted conclusion has an unsupported recorded argument shape"
    in
      prove (omitted_target ())
    end

  (* A successful producer knows its SMALL constructor template and the
     exact operands inserted at its holes. Preserve those occurrences when
     exporting the result, rather than asking a later TRANS to reanchor the
     entire realized operand DAG. The holes are pointer-checked DATA, not
     equality evidence: REFL/MK_COMB and local endpoint anchors prove every
     constructor. No INST, matcher or substitution is applied to the
     realized result, and no native comparison descends into an operand.

     This is optional producer retention. Both the original 8192 physical
     DAG ceiling and a prospective native template bound precede proof
     effects. A missing exact operand/topology leaves the old proof alone;
     the ordinary transitivity transport retains its unchanged allowance. *)
  exception ProducerRetentionDeclined
  fun retain_producer_conclusion template operands target theorem =
    let
      datatype plan = Hole of Term.term
        | Atom of Term.term * Term.term
        | App of Term.term * Term.term * plan * plan
      val maximum = SmtResource.max_skeleton_replay_dag_nodes
      fun no_binder term =
        if Term.is_abs term then raise ProducerRetentionDeclined else ()
      val _ = if SmtResource.dag_nodes_up_to_with_inspector no_binder
            maximum template <= maximum andalso Option.isSome
            (SmtReplayImport.bounded_raw_size maximum template) then ()
        else raise ProducerRetentionDeclined
      val admission = SmtWordGraph.new_type_admission ()
      fun admit term =
        SmtWordGraph.admit_primitive_type admission (Term.type_of term)
        handle Feedback.HOL_ERR error =>
          if SmtResource.is_limit error then
            raise ProducerRetentionDeclined
          else raise Feedback.HOL_ERR error
      fun prepare pattern actual expected =
        let
          val _ = List.app admit [pattern,actual,expected]
        in
          case List.find (fn (variable,_) =>
              Portable.pointer_eq (pattern,variable)) operands of
            SOME (_,operand) =>
              if Portable.pointer_eq (actual,operand) andalso
                 Portable.pointer_eq (expected,operand) then Hole operand
              else raise ProducerRetentionDeclined
          | NONE =>
              if Term.is_comb pattern andalso Term.is_comb actual andalso
                 Term.is_comb expected then
                App (actual,expected,
                  prepare (Term.rator pattern) (Term.rator actual)
                    (Term.rator expected),
                  prepare (Term.rand pattern) (Term.rand actual)
                    (Term.rand expected))
              else if not (Term.is_comb pattern) andalso
                      not (Term.is_abs pattern) andalso
                      not (Term.is_comb actual) andalso
                      not (Term.is_abs actual) andalso
                      not (Term.is_comb expected) andalso
                      not (Term.is_abs expected) andalso
                      Term.aconv actual expected then Atom (actual,expected)
              else raise ProducerRetentionDeclined
        end
      val plan = prepare template (Thm.concl theorem) target
      fun prove (Hole operand) = Thm.REFL operand
        | prove (Atom (actual,expected)) =
            (* Only variables/constants with prospectively admitted native
               Type trees reach ALPHA; never an application or binder. *)
            if Portable.pointer_eq (actual,expected) then Thm.REFL actual
            else Thm.ALPHA actual expected
        | prove (App (actual,expected,operator,operand)) =
            let val equality = Thm.MK_COMB (prove operator,prove operand)
            in
              (* Child endpoints are already EXACT pointers. Each native
                 comparison below can observe only this one outer node. *)
              Thm.TRANS (Thm.TRANS (Thm.REFL actual) equality)
                (Thm.REFL expected)
            end
    in Thm.EQ_MP (prove plan) theorem end
    handle ProducerRetentionDeclined => theorem
         | Conv.UNCHANGED => theorem

  (* Subsequent schematic producers export their owned constructor shells
     immediately. Keeping only SYM/BV canonical is insufficient: e.g. an
     unretained XOR identity can make CONG find its right operand first and
     expand it backwards. The original INST still occurs once;
     this optional checked transport never interns an opaque residue. *)
  fun observed_inst substitution theorem =
    let
      val instantiated = Thm.INST substitution theorem
      val template = Thm.concl theorem
      val operands = List.map
        (fn {redex,residue} => (redex,residue)) substitution
      val target = CPC_ProducerCandidate.candidate template operands
        (Thm.concl instantiated)
    in retain_producer_conclusion template operands target instantiated end

  (* The instance of [law] whose conclusion is [target].  Matching binds
     each variable of the law to an operand object of the target: a
     repeated variable compares one object with itself, and INST shares
     the objects, so no operand is traversed.  The redexes match returns
     are already at the target's types. *)
  fun law_instance law target =
    let val (terms, types) = Term.match_term (Thm.concl law) target
    in Thm.INST terms (Thm.INST_TYPE types law) end

  (* Implication laws of the Boolean rewrites, specialised once *)
  val imp_clauses = Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.IMP_CLAUSES)
  val true_implies_law = List.nth (imp_clauses, 0)  (* (T ==> t) = t *)
  val implies_true_law = List.nth (imp_clauses, 1)  (* (t ==> T) = T *)
  val implies_false_law = List.nth (imp_clauses, 4)  (* (t ==> F) = ~t *)

  (* R (if c then t else e) r = if c then R t r else R e r *)
  val cond_lift_law =
    let
      val relation = Term.mk_var ("R",
        Type.--> (Type.alpha, Type.--> (Type.beta, Type.bool)))
      val condition = Term.mk_var ("c", Type.bool)
      val then_term = Term.mk_var ("t", Type.alpha)
      val else_term = Term.mk_var ("e", Type.alpha)
      val right = Term.mk_var ("r", Type.beta)
      val rand = Drule.SPECL [relation, condition, then_term, else_term]
        (Thm.INST_TYPE
          [{redex = Type.beta, residue = Type.--> (Type.beta, Type.bool)}]
          boolTheory.COND_RAND)
      val rator = Drule.ISPECL
        [condition, Term.mk_comb (relation, then_term),
         Term.mk_comb (relation, else_term), right]
        boolTheory.COND_RATOR
    in Thm.TRANS (Thm.AP_THM rand right) rator end

  (* ~~w = w *)
  val not_not_law = Drule.SPEC_ALL wordsTheory.WORD_NOT_NOT

  (* w ?? w = 0w *)
  val xor_self_law = List.last
    (Drule.CONJUNCTS (Drule.SPEC_ALL wordsTheory.WORD_XOR_CLAUSES))

  (* w <<~ 0w = w, w >>>~ 0w = w and w >>~ 0w = w *)
  val (lsl_zero_law, lsr_zero_law, asr_zero_law) =
    let
      val word = Term.mk_var ("w", wordsSyntax.mk_word_type Type.alpha)
      val zero = wordsSyntax.mk_n2w (numSyntax.zero_tm, Type.alpha)
      fun law definition = Conv.CONV_RULE (Conv.RAND_CONV
          (Rewrite.REWRITE_CONV
            [wordsTheory.word_0_n2w, wordsTheory.SHIFT_ZERO]))
        (Drule.SPECL [word, zero] definition)
    in
      (law wordsTheory.word_lsl_bv_def, law wordsTheory.word_lsr_bv_def,
       law wordsTheory.word_asr_bv_def)
    end

  (* Multi-operand laws, for Library.law_specl *)
  val abs_gt_law = Library.specialised_law HolSmtTheory.smt_int_abs_gt
  val ediv_total_eq_law =
    Library.specialised_law HolSmtTheory.smt_ediv_total_eq_ediv
  val emod_total_eq_law =
    Library.specialised_law HolSmtTheory.smt_emod_total_eq_emod
  val ediv_total_neg_law =
    Library.specialised_law HolSmtTheory.smt_ediv_total_neg
  val emod_total_neg_law =
    Library.specialised_law HolSmtTheory.smt_emod_total_neg
  val update_apply_law = Library.specialised_law combinTheory.UPDATE_APPLY1
  val update_eq_law = Library.specialised_law combinTheory.UPDATE_EQ
  val update_id_law = Library.specialised_law combinTheory.APPLY_UPDATE_ID

  (* (a =+ b) f c = if c = a then b else f c *)
  val update_split_law =
    let
      val (variables, law) =
        Library.specialised_law combinTheory.APPLY_UPDATE_THM
    in
      (variables, Conv.CONV_RULE (Conv.RAND_CONV (Conv.RATOR_CONV
         (Conv.RATOR_CONV (Conv.RAND_CONV Conv.SYM_CONV)))) law)
    end

  (* [(a = b) = F] |- (a =+ x) f b = f b *)
  val update_other_law =
    let
      val (variables, law) = Library.specialised_law
        (Thm.CONJUNCT2 combinTheory.UPDATE_APPLY)
      val distinct = boolSyntax.dest_neg (#1 (boolSyntax.dest_imp
        (Thm.concl law)))
    in
      (variables, Thm.MP law (Drule.EQF_ELIM (Thm.ASSUME
         (boolSyntax.mk_eq (distinct, boolSyntax.F)))))
    end

  (* (a =+ f b) f b = f b *)
  val update_read_back_law =
    let
      val f = Term.mk_var ("f", Type.--> (Type.alpha, Type.beta))
      val a = Term.mk_var ("a", Type.alpha)
      val b = Term.mk_var ("b", Type.alpha)
      val read = Term.mk_comb (f, b)
      val target = boolSyntax.mk_eq (Term.list_mk_comb
        (combinSyntax.mk_update (a, read), [f, b]), read)
    in
      ([f, a, b], Drule.EQT_ELIM (Rewrite.REWRITE_CONV
        [combinTheory.APPLY_UPDATE_THM, boolTheory.COND_ID] target))
    end

  (* [(b = a) = F] |- (a =+ c) ((b =+ d) f) = (b =+ d) ((a =+ c) f) *)
  val update_commutes_law =
    let
      val (variables, law) =
        Library.specialised_law combinTheory.UPDATE_COMMUTES
      val (left, right) = boolSyntax.dest_eq (boolSyntax.dest_neg
        (#1 (boolSyntax.dest_imp (Thm.concl law))))
    in
      (variables, Thm.MP law (Drule.NOT_EQ_SYM (Drule.EQF_ELIM (Thm.ASSUME
         (boolSyntax.mk_eq (boolSyntax.mk_eq (right, left), boolSyntax.F))))))
    end

  (* [target], with each distinct operand object that is not an atom
     abstracted to a fresh variable, proved by [prove] and instantiated
     back.  The walk stops at the operands, so [prove] sees only the
     rule's own shell around them, whatever their unfolded size.  The
     shell can have as many operands as a premise has conjuncts: plain
     INST keeps the instance linear in it, where observed_inst proves
     each shell node again.  With only atoms, [prove] gets [target]. *)
  fun schematic prove operands target =
    case List.filter
        (fn operand => not (Term.is_var operand orelse Term.is_const operand))
        operands of
      [] => prove target
    | compound =>
        let
          val variables = SmtPointerTable.new
            {hint = SmtReplayImport.pointer_code 4, initial = 7,
             plateau = 4093}
          fun add (operand, instances) =
            if Option.isSome (SmtPointerTable.lookup variables operand)
            then instances
            else
              let val variable = Term.genvar (Term.type_of operand) in
                SmtPointerTable.insert variables operand variable;
                {redex = variable, residue = operand} :: instances
              end
          val instances = List.foldl add [] compound
          fun abstract term =
            case SmtPointerTable.lookup variables term of
              SOME variable => variable
            | NONE =>
                if Term.is_comb term then
                  let
                    val (operator, operand) = Term.dest_comb term
                    val operator' = abstract operator
                    val operand' = abstract operand
                  in
                    if Portable.pointer_eq (operator, operator') andalso
                       Portable.pointer_eq (operand, operand')
                    then term
                    else Term.mk_comb (operator', operand')
                  end
                else term
        in Thm.INST instances (prove (abstract target)) end

  (* [target] from [premise], by a tautology over the premise's operands *)
  fun schematic_consequence operands premise target =
    Thm.MP (schematic tautLib.TAUT_PROVE operands
      (boolSyntax.mk_imp (Thm.concl premise, target))) premise

  (* Congruence owns an application spine, not the bodies of its operands.
     Canonical parser constructors are only candidates: the same checked
     template bridge verifies their exact opaque child occurrences. *)
  fun retain_application_endpoints theorem =
    let
      val (left,right) = boolSyntax.dest_eq (Thm.concl theorem)
      val maximum = SmtResource.max_skeleton_replay_dag_nodes
      val admission = SmtWordGraph.new_type_admission ()
      fun spine term =
        let
          fun strip remaining term args =
            if remaining = 0 then raise ProducerRetentionDeclined
            else if Term.is_comb term then
              let val (operator,operand) = Term.dest_comb term in
                strip (remaining-1) operator (operand::args)
              end
            else (term,args)
          val (head,args) = strip maximum term []
          val terms = head::args
          (* Native construction also compares types. Admit them before
             building even this small schema; operands stay opaque. *)
          val _ = List.app (fn term =>
            SmtWordGraph.admit_primitive_type admission (Term.type_of term))
            terms
          val variables = List.map (Term.genvar o Term.type_of) terms
        in (Term.list_mk_comb (hd variables,tl variables),
            ListPair.zip (variables,terms)) end
      val (left_template,left_operands) = spine left
      val (right_template,right_operands) = spine right
      val template = boolSyntax.mk_eq (left_template,right_template)
      val operands = left_operands @ right_operands
      val target = CPC_ProducerCandidate.candidate template operands
        (Thm.concl theorem)
    in retain_producer_conclusion template operands target theorem end
    handle ProducerRetentionDeclined => theorem
         | Conv.UNCHANGED => theorem
         | error as Feedback.HOL_ERR detail =>
             if SmtResource.is_limit detail then theorem
             else raise error

  (* Whether [terms] unfold to far more application nodes than they have
     distinct ones (SmtPointerTable.shared_enough from 16).  The fallback
     uses the schematic proof only after the legacy tactic declines. *)
  fun shared_operands terms =
    SmtPointerTable.shared_enough 16
      (fn term =>
         if Term.is_comb term then [Term.rator term, Term.rand term]
         else [])
      {hint = SmtResource.pointer_code, same = Portable.pointer_eq} terms

  (* A duplicated COND layer contributes at least five nodes besides
     the two copies of its child. Check the first unfolded-size cutoff
     without walking a tree or building a sharing table. *)
  fun large_conditional_divisor term =
    let
      fun large bound term =
        bound <= 1 orelse
        let val (_, left, right) = boolSyntax.dest_cond term
        in Portable.pointer_eq (left, right) andalso
           large ((bound - 4) div 2) left
        end handle Feedback.HOL_ERR _ => false
    in large (16 * 16 + 1) term end

  local
    open Thm boolSyntax

    (* Use the actual registered theorem, with the three premise shapes
       checked once. Its six independent variables are instantiated
       together after the contextual conversions. Successive GEN/SPEC
       of the opened rule would repeatedly rebuild the matched terms. *)
    val conditional_rule = List.find (fn rule =>
        let
          val (_,body) = strip_forall (concl rule)
          val (_,tail) = dest_imp body
          val (_,tail) = dest_imp tail
          val (_,result) = dest_imp tail
        in is_cond (lhs result) end handle Feedback.HOL_ERR _ => false)
      (#congs (simpLib.dest_ssfrag boolSimps.CONG_ss))

    fun one_instantiation rule =
      let
        fun bind redex residue = {redex = redex, residue = residue}
        val template = INST_TYPE [bind Type.alpha intSyntax.int_ty]
          (Drule.GSPEC (Drule.GEN_ALL rule))
        val (guard_eq, tail) = dest_imp (concl template)
        val (left_imp, tail) = dest_imp tail
        val (right_imp, result) = dest_imp tail
        val (old, next) = dest_eq result
        val (g,l,r) = dest_cond old
        val (g',l',r') = dest_cond next
        val vars = [g,l,r,g',l',r']
        val valid = null (hyp template) andalso List.all Term.is_var vars
          andalso HOLset.numItems (HOLset.fromList Term.compare vars) = 6
          andalso Term.aconv guard_eq (mk_eq (g,g'))
          andalso Term.aconv left_imp (mk_imp (g',mk_eq (l,l')))
          andalso Term.aconv right_imp (mk_imp (mk_neg g',mk_eq (r,r')))
        fun assemble depther (guard,left,right) =
          let
            fun evaluate assms t =
              let val oper = Term.rator (Term.rator (mk_eq (t,t))) in
                (depther (assms,oper) t, true)
                handle Feedback.HOL_ERR _ => (REFL t,false)
              end
            val (guard_th, guard_changed) = evaluate [] guard
            val guard' = rhs (concl guard_th)
            val negative = mk_neg guard'
            val (left_th,left_changed) = evaluate [ASSUME guard'] left
            val negative_th = ASSUME negative
            val right_context = Conv.CONV_RULE
              (depther ([],equality)) negative_th
              handle Feedback.HOL_ERR _ => negative_th
            val (right_th,right_changed) = evaluate [right_context] right
          in
            if guard_changed orelse left_changed orelse right_changed then
              let
                val opened = INST [bind g guard, bind l left, bind r right,
                  bind g' guard', bind l' (rhs (concl left_th)),
                  bind r' (rhs (concl right_th))] template
              in
                MP (MP (MP opened guard_th) (DISCH guard' left_th))
                  (DISCH negative right_th)
              end
            else raise Conv.UNCHANGED
          end
        fun replace (old : Opening.congproc) relation =
          let val original = old relation in
            fn (args as {depther,...}) => fn term =>
              case Lib.total dest_cond term of
                SOME (parts as (_,left,_)) =>
                  if Type.compare (Term.type_of left,intSyntax.int_ty) = EQUAL
                  then assemble depther parts
                  else original args term
              | NONE => original args term
          end
      in if valid then SOME (rule,replace) else NONE end
      handle Feedback.HOL_ERR _ => NONE

    val conditional = Option.mapPartial one_instantiation conditional_rule

    fun extra_equality (preorder as Travrules.PREORDER (rel,_,_)) =
      Term.same_const rel equality andalso
      not (Portable.pointer_eq (preorder,Travrules.EQ_preorder))

    fun relsimp_equality ({refl,...} : simpLib.relsimpdata) =
      let val (_,body) = strip_forall (concl refl)
      in Term.same_const (Term.rator (Term.rator body)) equality end
  in
    (* Native traversal orders congruences from the newest simpset
       fragment to the oldest, then its default equality congruence.
       Deletions affect the rewrite net, and weakeners add procedures
       to the separate weakening list. Keep the actual procedures in
       order and replace only the registered conditional. *)
    fun q3_conditional_conv ss rules =
      case conditional of
        NONE => NONE
      | SOME (rule,replace) =>
          let
            val {history,...} = simpLib.dest_simpset ss
            val config = simpLib.traverseconfig_for_ss ss
            val plain =
              case config of
                {subgoaler=NONE,solvers=[],cond_depth=NONE,term_ord=NONE} =>
                  true
              | _ => false
            val {rewriters,dprocs,relation,travrules,limit} =
              if plain then simpLib.traversedata_for_ss ss
              else #1 (simpLib.xtraversedata_for_ss ss)
            val Travrules.TRAVRULES {relations,congprocs,weakenprocs} =
              travrules
            fun sources [] = []
              | sources (simpLib.FRAGMENT {fragment,...} :: rest) =
                  let val {congs,threaded_congs,relsimps,...} =
                        simpLib.dest_ssfrag fragment
                  in
                    if not (null threaded_congs) then
                      raise ERR "q3_conditional_conv" "threaded congruences"
                    else if List.exists relsimp_equality relsimps then
                      raise ERR "q3_conditional_conv" "custom equality preorder"
                    else congs @ sources rest
                  end
              | sources (simpLib.WEAKENER (rels,_,_) :: rest) =
                  if List.exists extra_equality rels then
                    raise ERR "q3_conditional_conv" "custom equality preorder"
                  else sources rest
              | sources (_ :: rest) = sources rest
            fun corresponding installed [] [base] =
                  if installed then SOME [base] else NONE
              | corresponding installed (source::rest) (proc::tail) =
                  if Portable.pointer_eq (source,rule) then
                    Option.map (fn procs => replace proc :: procs)
                      (corresponding true rest tail)
                  else Option.map (fn procs => proc :: procs)
                    (corresponding installed rest tail)
              | corresponding _ _ _ = NONE
            fun traverse congprocs =
              let
                val data =
                  {rewriters=rewriters,dprocs=dprocs,relation=relation,
                   limit=limit,travrules=Travrules.TRAVRULES
                     {relations=relations,congprocs=congprocs,
                      weakenprocs=weakenprocs}}
              in
                Conv.TRY_CONV
                  (if plain then Traverse.TRAVERSE data rules
                   else Traverse.XTRAVERSE (data,config) rules)
              end
          in
            Option.map traverse
              (corresponding false (sources (rev history)) congprocs)
          end handle Feedback.HOL_ERR _ => NONE
  end

  (* [~(n = 0), n int_divides t] |- smt_emod_total t n = 0, with fewer
     hypotheses where the simplifier decides the divisibility *)
  fun divisible_elim n t =
    let
      val guard =
        boolSyntax.mk_neg (boolSyntax.mk_eq (n, intSyntax.zero_tm))
      val divisible = intSyntax.mk_divides (n, t)
      val total_eq = Thm.MP (Library.law_specl emod_total_eq_law [t, n])
        (Thm.ASSUME guard)
      val ss = bossLib.srw_ss ()
      val rules = [integerTheory.EMOD_DEF, integerTheory.INT_ABS]
      val simp =
        case if large_conditional_divisor n then q3_conditional_conv ss rules
             else NONE of
          SOME conv => Tactic.CONV_TAC conv
        | NONE => bossLib.SIMP_TAC ss rules
      val remainder_zero = Tactical.TAC_PROOF
        (([guard, divisible],
          boolSyntax.mk_eq
            (SmtLib_Theories.mk_int_emod (t, n), intSyntax.zero_tm)),
         Tactical.THEN
           (simp,
            Tactical.THEN (Tactic.COND_CASES_TAC,
              metisLib.METIS_TAC
                [integerTheory.INT_DIVIDES_MOD0,
                 integerTheory.INT_DIVIDES_NEG])))
    in
      Thm.TRANS total_eq remainder_zero
    end

  (* The same over variables, so with both hypotheses *)
  val divisible_elim_law = ThreadCell.new (fn () =>
    let
      val n = Term.mk_var ("n", intSyntax.int_ty)
      val t = Term.mk_var ("t", intSyntax.int_ty)
    in ([n, t], divisible_elim n t) end)

  (* The laws of the arith-mod-over-mod rules, which hold of any operands
     and context, so are applied without looking inside them *)
  val emod_total_absorb_law =
    Library.specialised_law HolSmtTheory.smt_emod_total_absorb
  val emod_total_add_laws =
    (Library.specialised_law HolSmtTheory.smt_emod_total_add_left,
     Library.specialised_law HolSmtTheory.smt_emod_total_add_right)
  val emod_total_mult_laws =
    (Library.specialised_law HolSmtTheory.smt_emod_total_mult_left,
     Library.specialised_law HolSmtTheory.smt_emod_total_mult_right)

  fun replay_rare_rewrite name args =
    let
      val smt_emod_total_tm = Term.prim_mk_const
        {Thy = "HolSmt", Name = "smt_emod_total"}
      fun smt_emod_total (a, b) = Term.list_mk_comb
        (smt_emod_total_tm, [a, b])
      fun bool_xor (left, right) = Term.list_mk_comb
        (Term.prim_mk_const {Thy = "HolSmt", Name = "xor"},
         [left, right])
      fun arith_leq (left, right) =
        intSyntax.mk_leq (left, right)
        handle Feedback.HOL_ERR _ => realSyntax.mk_leq (left, right)
      fun arith_geq (left, right) =
        intSyntax.mk_geq (left, right)
        handle Feedback.HOL_ERR _ => realSyntax.mk_geq (left, right)
      fun arith_ite_lift relation
          [condition, then_term, else_term, right] =
        law_instance cond_lift_law (boolSyntax.mk_eq
          (relation
             (boolSyntax.mk_cond (condition, then_term, else_term), right),
           boolSyntax.mk_cond
             (condition, relation (then_term, right),
              relation (else_term, right))))
        | arith_ite_lift _ _ =
            raise ERR name "expected condition, branches, and right operand"
      fun guard_not_zero term = boolSyntax.mk_neg
        (boolSyntax.mk_eq (term, intSyntax.zero_tm))
      fun guarded name guard target tactic =
        let
          val thm = Tactical.TAC_PROOF (([guard], target), tactic)
        in
          (Thm.MP thm
             (Tactical.TAC_PROOF (([], guard), intLib.ARITH_TAC))
           handle Feedback.HOL_ERR _ => thm)
        end
      fun guard_thm guard =
        Tactical.TAC_PROOF (([], guard), intLib.ARITH_TAC)
        handle Feedback.HOL_ERR _ => Thm.ASSUME guard
      (* ALL_DISTINCT [x1; ...; xn] = R holds of any elements when R
         conjoins ~(xi = xj) once for every pair i < j, in any nesting,
         order and orientation.  One pass over R both checks that, by the
         elements' objects, and rebuilds R over variables v1, ..., vn,
         where the left side unfolds to C, the pairs in order; the pair
         theorems of each side, oriented by NOT_EQ_SYM, assemble the
         other, and INST puts the elements back, so the proof is linear
         in the pairs and never opens an element.  R = F holds when two
         positions hold one object, proved over the abstracted elements.
         Any other R can depend on what the elements are, so goes to the
         simplifier whole. *)
      fun distinct_lemma target =
        let
          fun prove goal = Tactical.TAC_PROOF (([], goal),
            bossLib.SIMP_TAC (bossLib.srw_ss())
              [HolSmtTheory.ALL_DISTINCT_NIL,
               HolSmtTheory.ALL_DISTINCT_CONS])
          (* |- ALL_DISTINCT [v1; ...; vn] = general, n >= 2 *)
          fun expanded element_type variables general =
            let
              val n = Vector.length variables
              val index = Vector.foldli
                (fn (i, variable, map) =>
                   Redblackmap.insert (map, variable, i))
                (Redblackmap.mkDict Term.compare) variables
              fun pair term =
                let val (left, right) =
                  boolSyntax.dest_eq (boolSyntax.dest_neg term)
                in
                  (Redblackmap.find (index, left),
                   Redblackmap.find (index, right))
                end
              fun slot (i, j) = Int.min (i, j) * n + Int.max (i, j)
              val pairs = Array.array (n * n, boolTheory.TRUTH)
              fun spread theorem term =
                if boolSyntax.is_conj term then
                  let val (left, right) = boolSyntax.dest_conj term in
                    spread (Thm.CONJUNCT1 theorem) left;
                    spread (Thm.CONJUNCT2 theorem) right
                  end
                else
                  let val (i, j) = pair term in
                    Array.update (pairs, slot (i, j),
                      if i < j then theorem else Drule.NOT_EQ_SYM theorem)
                  end
              fun assemble term =
                if boolSyntax.is_conj term then
                  let val (left, right) = boolSyntax.dest_conj term in
                    Thm.CONJ (assemble left) (assemble right)
                  end
                else
                  let
                    val (i, j) = pair term
                    val theorem = Array.sub (pairs, slot (i, j))
                  in
                    if i < j then theorem else Drule.NOT_EQ_SYM theorem
                  end
              val unfolded = Library.all_distinct_unfolded (listSyntax.mk_list
                (Vector.foldr op:: [] variables, element_type))
              val ordered = boolSyntax.rhs (Thm.concl unfolded)
              val _ = spread (Thm.ASSUME ordered) ordered
              val forward = assemble general
              val _ = spread (Thm.ASSUME general) general
              val backward = assemble ordered
            in
              Thm.TRANS unfolded (Drule.IMP_ANTISYM_RULE
                (Thm.DISCH ordered forward) (Thm.DISCH general backward))
            end
          fun lemma (elements, element_type) right =
            let
              val n = List.length elements
              val positions = SmtPointerTable.new
                {hint = SmtReplayImport.pointer_code 4, initial = 7,
                 plateau = 4093}
              fun place (term, (i, repeated)) =
                if Option.isSome (SmtPointerTable.lookup positions term)
                then (i + 1, true)
                else (SmtPointerTable.insert positions term i;
                      (i + 1, repeated))
              val (_, repeated) = List.foldl place (0, false) elements
              (* R over the variables, if R conjoins each pair once *)
              fun generalised () =
                let
                  val variables = Vector.fromList
                    (List.map (fn _ => Term.genvar element_type) elements)
                  val seen = Array.array (n * n, false)
                  fun literal term =
                    case Lib.total (boolSyntax.dest_eq o boolSyntax.dest_neg)
                        term of
                      SOME (left, right) =>
                        (case (SmtPointerTable.lookup positions left,
                               SmtPointerTable.lookup positions right) of
                           (SOME i, SOME j) =>
                             let val k = Int.min (i, j) * n + Int.max (i, j)
                             in
                               if i = j orelse Array.sub (seen, k) then NONE
                               else
                                 (Array.update (seen, k, true);
                                  SOME (boolSyntax.mk_neg (boolSyntax.mk_eq
                                    (Vector.sub (variables, i),
                                     Vector.sub (variables, j)))))
                             end
                         | _ => NONE)
                    | NONE => NONE
                  fun rebuild term =
                    if boolSyntax.is_conj term then
                      let val (left, right) = boolSyntax.dest_conj term in
                        case rebuild left of
                          SOME left' =>
                            Option.map (fn right' =>
                                boolSyntax.mk_conj (left', right'))
                              (rebuild right)
                        | NONE => NONE
                      end
                    else literal term
                in
                  Option.map (fn general => (variables, general))
                    (rebuild right)
                end
            in
              if Term.same_const right boolSyntax.F then
                (* a closed element stays: the simplifier evaluates it *)
                schematic prove
                  (if repeated
                   then List.filter
                     (Library.exists_shared_subterm Term.is_var) elements
                   else [])
                  target
              else if repeated orelse
                      List.length (boolSyntax.strip_conj right) <>
                      n * (n - 1) div 2
              then prove target
              else
                case generalised () of
                  SOME (variables, general) =>
                    Thm.INST
                      (ListPair.map
                         (fn (variable, element) =>
                            {redex = variable, residue = element})
                         (Vector.foldr op:: [] variables, elements))
                      (expanded element_type variables general)
                | NONE => prove target
            end
        in
          case Lib.total boolSyntax.dest_eq target of
            SOME (left, right) =>
              (case Lib.total (listSyntax.dest_list o
                     listSyntax.dest_all_distinct) left of
                 SOME list => lemma list right
               | NONE => prove target)
          | NONE => prove target
        end
      fun total_eq_ediv a b = Library.law_specl ediv_total_eq_law [a, b]
      fun total_eq_emod a b = Library.law_specl emod_total_eq_law [a, b]
      fun list_terms term =
        #1 (listSyntax.dest_list term)
        handle Feedback.HOL_ERR _ =>
          raise ERR name "expected a CPC :list argument"
      fun fold_int operation terms =
        case terms of
          [] => intSyntax.zero_tm
        | first :: rest => List.foldl
            (fn (right, left) => operation (left, right)) first rest
      (* [~(c = 0)] |- smt_emod_total (smt_emod_total r c) c =
         smt_emod_total r c *)
      fun absorbed c r =
        Thm.MP (Library.law_specl emod_total_absorb_law [c, r])
          (Thm.ASSUME (guard_not_zero c))
      (* [~(c = 0)] |- smt_emod_total (fold (ts @ [smt_emod_total r c] @
         ss)) c = smt_emod_total (fold (ts @ [r] @ ss)) c, from absorbed
         by the congruence laws along the context: no operand is looked
         inside *)
      fun mod_congruence c ts r ss (left_law, right_law) operation =
        let
          val nonzero = Thm.ASSUME (guard_not_zero c)
          fun congruence law (theorem, s) =
            let
              val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
            in
              Thm.MP (Thm.MP (Library.law_specl law
                  [c, Term.rand (Term.rator left),
                   Term.rand (Term.rator right), s])
                nonzero)
                theorem
            end
          val prefixed = case ts of
              [] => absorbed c r
            | _ => congruence right_law (absorbed c r, fold_int operation ts)
        in
          List.foldl (fn (s, theorem) => congruence left_law (theorem, s))
            prefixed ss
        end
      fun mod_context c ts r ss laws operation =
        let
          val ts = list_terms ts
          val ss = list_terms ss
          val inner = smt_emod_total (r, c)
          val left_context = fold_int operation (ts @ [inner] @ ss)
          val right_context = fold_int operation (ts @ [r] @ ss)
          val target = boolSyntax.mk_eq
            (smt_emod_total (left_context, c),
             smt_emod_total (right_context, c))
          val guard = guard_not_zero c
        in
          guarded name guard target
            (bossLib.ASM_SIMP_TAC (bossLib.srw_ss())
              [HolSmtTheory.smt_emod_total_def,
               integerTheory.EMOD_DEF,
               integerTheory.INT_MOD_MOD,
               integerTheory.INT_MOD_ADD_MULTIPLES])
          handle primary as Feedback.HOL_ERR _ =>
            if shared_operands (c :: r :: ts @ ss) then
              (mod_congruence c ts r ss laws operation
               handle Feedback.HOL_ERR _ => raise primary)
            else raise primary
        end
      fun mod_context_add args =
        (case args of
           [c, ts, r, ss] => mod_context c ts r ss emod_total_add_laws intSyntax.mk_plus
         | _ => raise ERR name "expected c, ts, r, ss arguments")
      fun mod_context_mult args =
        (case args of
           [c, ts, r, ss] => mod_context c ts r ss emod_total_mult_laws intSyntax.mk_mult
         | _ => raise ERR name "expected c, ts, r, ss arguments")
    in case (name, args) of
      ("exists-elim", [target]) =>
        let
        in
          Tactical.TAC_PROOF (([], target),
            bossLib.SIMP_TAC (bossLib.srw_ss()) [boolTheory.NOT_FORALL_THM])
        end
    | ("bool-double-not-elim", [p]) =>
        let
          val variable = Term.genvar Type.bool
          val law = Thm.SPEC variable (Thm.CONJUNCT1 boolTheory.NOT_CLAUSES)
        in observed_inst [{redex = variable, residue = p}] law end
    | ("bool-impl-elim", [left, right]) =>
        let
          val left_variable = Term.genvar Type.bool
          val right_variable = Term.genvar Type.bool
          val law = Drule.SPECL [left_variable, right_variable]
            boolTheory.IMP_DISJ_THM
        in
          observed_inst
            [{redex = left_variable, residue = left},
             {redex = right_variable, residue = right}] law
        end
    | ("bool-eq-false", [p]) =>
        let
          val variable = Term.genvar Type.bool
          val law = List.nth (Drule.CONJUNCTS
            (Thm.SPEC variable boolTheory.EQ_CLAUSES), 3)
        in observed_inst [{redex = variable, residue = p}] law end
    | ("bool-eq-true", [p]) =>
        let
          val variable = Term.genvar Type.bool
          val law = List.nth (Drule.CONJUNCTS
            (Thm.SPEC variable boolTheory.EQ_CLAUSES), 1)
        in observed_inst [{redex = variable, residue = p}] law end
    | ("bool-xor-comm", [left, right]) =>
        let
          val left_variable = Term.genvar Type.bool
          val right_variable = Term.genvar Type.bool
          val law = xor_tautology (boolSyntax.mk_eq
            (bool_xor (left_variable, right_variable),
             bool_xor (right_variable, left_variable)))
        in
          observed_inst
            [{redex = left_variable, residue = left},
             {redex = right_variable, residue = right}] law
        end
    | ("bool-xor-false", [p]) =>
        let
          val variable = Term.genvar Type.bool
          val law = xor_tautology (boolSyntax.mk_eq
            (bool_xor (variable, boolSyntax.F), variable))
        in observed_inst [{redex = variable, residue = p}] law end
    | ("bool-xor-true", [p]) =>
        let
          val variable = Term.genvar Type.bool
          val law = xor_tautology (boolSyntax.mk_eq
            (bool_xor (variable, boolSyntax.T),
             boolSyntax.mk_neg variable))
        in observed_inst [{redex = variable, residue = p}] law end
    | ("bool-impl-false1", [p]) =>
        law_instance implies_false_law (boolSyntax.mk_eq
          (boolSyntax.mk_imp (p, boolSyntax.F), boolSyntax.mk_neg p))
    | ("bool-impl-true1", [p]) =>
        law_instance implies_true_law (boolSyntax.mk_eq
          (boolSyntax.mk_imp (p, boolSyntax.T), boolSyntax.T))
    | ("bool-impl-true2", [p]) =>
        law_instance true_implies_law (boolSyntax.mk_eq
          (boolSyntax.mk_imp (boolSyntax.T, p), p))
    | ("bool-eq-nrefl", [p]) =>
        law_instance HolSmtTheory.polarity_eq_neg (boolSyntax.mk_eq
          (boolSyntax.mk_eq (p, boolSyntax.mk_neg p), boolSyntax.F))
    | ("eq-symm", [left, right]) =>
        let
          val left_right = boolSyntax.mk_eq (left,right)
          val right_left = boolSyntax.mk_eq (right,left)
          val l = Term.genvar (Term.type_of left)
          val r = Term.genvar (Term.type_of right)
          val lr = boolSyntax.mk_eq (l,r)
          val rl = boolSyntax.mk_eq (r,l)
          val template = boolSyntax.mk_eq (lr,rl)
          (* IMP_ANTISYM_RULE specializes twice. Do that on the small
             template, not after inserting an already realized operand:
             the second specialization otherwise rebuilds the first. *)
          val small = Drule.IMP_ANTISYM_RULE
            (Thm.DISCH lr (Thm.SYM (Thm.ASSUME lr)))
            (Thm.DISCH rl (Thm.SYM (Thm.ASSUME rl)))
          val theorem = observed_inst
            [{redex=l,residue=left},{redex=r,residue=right}] small
          val operands = [(l,left),(r,right)]
          val target = CPC_ProducerCandidate.candidate template operands
            (boolSyntax.mk_eq (left_right,right_left))
        in retain_producer_conclusion template operands target theorem end
    | ("bool-not-eq-elim2", [left, right]) =>
        schematic (tautology name) [left, right] (boolSyntax.mk_eq
          (boolSyntax.mk_neg (boolSyntax.mk_eq (left, right)),
           boolSyntax.mk_eq (left, boolSyntax.mk_neg right)))
    | ("bool-not-eq-elim1", [left, right]) =>
        schematic (tautology name) [left, right] (boolSyntax.mk_eq
          (boolSyntax.mk_neg (boolSyntax.mk_eq (left, right)),
           boolSyntax.mk_eq (boolSyntax.mk_neg left, right)))
    | ("distinct-elim", [target]) => distinct_lemma target
    | ("distinct-false", [target]) => distinct_lemma target
    | ("eq-ite-lift", operands as [_, _, _, _]) =>
        arith_ite_lift boolSyntax.mk_eq operands
    | ("arith-leq-ite-lift", operands) =>
        arith_ite_lift arith_leq operands
    | ("arith-geq-ite-lift", operands) =>
        arith_ite_lift arith_geq operands
    | ("bool-or-taut2", [prefix, atom, middle, suffix]) =>
        let
          fun disjuncts term =
            if Term.aconv term boolSyntax.F then []
            else boolSyntax.strip_disj term
          val prefix = disjuncts prefix
          val middle = disjuncts middle
          val suffix = disjuncts suffix
        in
          schematic (tautology name) (atom :: prefix @ middle @ suffix)
            (boolSyntax.mk_eq (boolSyntax.list_mk_disj (prefix @
               [boolSyntax.mk_neg atom] @ middle @ [atom] @ suffix),
             boolSyntax.T))
        end
    | ("bool-or-de-morgan", [left, right, rest]) =>
        let
          val tail = if Term.aconv rest boolSyntax.F then right
            else boolSyntax.mk_disj (right, rest)
        in
          schematic (tautology name) [left, right, rest] (boolSyntax.mk_eq
            (boolSyntax.mk_neg (boolSyntax.mk_disj (left, tail)),
             boolSyntax.mk_conj (boolSyntax.mk_neg left, boolSyntax.mk_neg tail)))
        end
    | ("bool-and-de-morgan", [left, right, rest]) =>
        let
          val tail = if Term.aconv rest boolSyntax.T then right
            else boolSyntax.mk_conj (right, rest)
        in
          schematic (tautology name) [left, right, rest] (boolSyntax.mk_eq
            (boolSyntax.mk_neg (boolSyntax.mk_conj (left, tail)),
             boolSyntax.mk_disj (boolSyntax.mk_neg left, boolSyntax.mk_neg tail)))
        end
    | ("bool-implies-de-morgan", [left, right]) =>
        schematic (tautology name) [left, right] (boolSyntax.mk_eq
          (boolSyntax.mk_neg (boolSyntax.mk_imp (left, right)),
           boolSyntax.mk_conj (left, boolSyntax.mk_neg right)))
    | ("distinct-binary-elim", [left, right]) =>
        law_instance Library.distinct_pair_law (boolSyntax.mk_eq
          (listSyntax.mk_all_distinct
             (listSyntax.mk_list ([left, right], Term.type_of left)),
           boolSyntax.mk_neg (boolSyntax.mk_eq (left, right))))
    | ("array-read-over-write-split",
       [array, index, value, update_index]) =>
        (Library.law_specl update_split_law
           [array, update_index, value, index]
         handle Feedback.HOL_ERR holerr =>
           raise ERR "array-read-over-write-split"
             ("APPLY_UPDATE_THM instantiation failed: " ^
              Feedback.message_of holerr))
    | ("array-read-over-write", [array, index, value]) =>
        Library.law_specl update_apply_law [index, value, array]
    | ("array-read-over-write2", [array, update_index, index, value]) =>
        (* writing the value read at [index] needs no guard *)
        if Term.aconv value (Term.mk_comb (array, index)) then
          Library.law_specl update_read_back_law [array, update_index, index]
        else
          Library.law_specl update_other_law
            [update_index, index, value, array]
    | ("array-store-overwrite", [array, index, old_value, new_value]) =>
        Library.law_specl update_eq_law [array, index, old_value, new_value]
    | ("array-store-self", [array, index]) =>
        Library.law_specl update_id_law [array, index]
    | ("array-store-swap",
       [array, left_index, right_index, left_value, right_value]) =>
        Library.law_specl update_commutes_law
          [array, right_index, left_index, right_value, left_value]
    | ("absorb", [target]) =>
        if is_reglan_equiv target then SmtRegLanProve.rewrite target
        else let
          fun schematic_absorb () =
            let
              val (left, right) = boolSyntax.dest_eq target
              val variable = Term.genvar Type.bool
              fun instantiate law operand = observed_inst
                [{redex = variable, residue = operand}] law
              val conj_left_law = tautLib.TAUT_PROVE (boolSyntax.mk_eq
                (boolSyntax.mk_conj (boolSyntax.F, variable), boolSyntax.F))
              val conj_right_law = tautLib.TAUT_PROVE (boolSyntax.mk_eq
                (boolSyntax.mk_conj (variable, boolSyntax.F), boolSyntax.F))
              val disj_left_law = tautLib.TAUT_PROVE (boolSyntax.mk_eq
                (boolSyntax.mk_disj (boolSyntax.T, variable), boolSyntax.T))
              val disj_right_law = tautLib.TAUT_PROVE (boolSyntax.mk_eq
                (boolSyntax.mk_disj (variable, boolSyntax.T), boolSyntax.T))
              fun nested_absorb dest absorber left_law right_law term =
                if Term.aconv term absorber then Thm.REFL term
                else
                  let
                    val (first, second) = dest term
                    val (application, _) = Term.dest_comb term
                    val (operator, _) = Term.dest_comb application
                    fun through_right theorem =
                      let
                        val congruence = Thm.MK_COMB
                          (Thm.MK_COMB (Thm.REFL operator,
                            Thm.REFL first), theorem)
                        val congruence = Thm.TRANS
                          (Thm.REFL term) congruence
                      in Thm.TRANS congruence
                        (instantiate right_law first) end
                    fun through_left theorem =
                      let
                        val congruence = Thm.MK_COMB
                          (Thm.MK_COMB (Thm.REFL operator, theorem),
                            Thm.REFL second)
                        val congruence = Thm.TRANS
                          (Thm.REFL term) congruence
                      in Thm.TRANS congruence
                        (instantiate left_law second) end
                  in
                    through_right
                      (nested_absorb dest absorber left_law right_law second)
                    handle Feedback.HOL_ERR _ =>
                      through_left
                        (nested_absorb dest absorber left_law right_law first)
                  end
            in
              if Term.aconv right boolSyntax.F andalso
                 Option.isSome (Lib.total boolSyntax.dest_conj left) then
                nested_absorb boolSyntax.dest_conj boolSyntax.F
                  conj_left_law conj_right_law left
              else if Term.aconv right boolSyntax.T andalso
                      Option.isSome (Lib.total boolSyntax.dest_disj left) then
                nested_absorb boolSyntax.dest_disj boolSyntax.T
                  disj_left_law disj_right_law left
              else case Lib.total boolSyntax.dest_conj left of
                SOME (first, second) =>
                  if Term.aconv first boolSyntax.F andalso
                     Term.aconv right boolSyntax.F then
                    instantiate
                      (tautLib.TAUT_PROVE (boolSyntax.mk_eq
                        (boolSyntax.mk_conj (boolSyntax.F, variable),
                         boolSyntax.F))) second
                  else if Term.aconv second boolSyntax.F andalso
                          Term.aconv right boolSyntax.F then
                    instantiate
                      (tautLib.TAUT_PROVE (boolSyntax.mk_eq
                        (boolSyntax.mk_conj (variable, boolSyntax.F),
                         boolSyntax.F))) first
                  else raise ERR "absorb" "not conjunction absorption"
              | NONE =>
                  (case Lib.total boolSyntax.dest_disj left of
                     SOME (first, second) =>
                       if Term.aconv first boolSyntax.T andalso
                          Term.aconv right boolSyntax.T then
                         instantiate
                           (tautLib.TAUT_PROVE (boolSyntax.mk_eq
                             (boolSyntax.mk_disj

                                (boolSyntax.T, variable), boolSyntax.T)))
                           second
                       else if Term.aconv second boolSyntax.T andalso
                               Term.aconv right boolSyntax.T then
                         instantiate
                           (tautLib.TAUT_PROVE (boolSyntax.mk_eq
                             (boolSyntax.mk_disj
                                (variable, boolSyntax.T), boolSyntax.T)))
                           first
                       else raise ERR "absorb" "not disjunction absorption"
                   | NONE => raise ERR "absorb" "not Boolean absorption")
            end
        in
          schematic_absorb ()
          handle Feedback.HOL_ERR _ =>
            (profile "CPC(rung:RARE/absorb/simp)" Tactical.TAC_PROOF
               (([], target), bossLib.SIMP_TAC boolSimps.bool_ss [])
             handle Feedback.HOL_ERR _ =>
               profile "CPC(rung:RARE/absorb/word_arith)"
                 wordsLib.WORD_ARITH_PROVE target)
        end
    | ("arith-div-total-zero-real", [term]) =>
        law_instance SmtReplayCanon.real_div_zero_law (boolSyntax.mk_eq
          (realSyntax.mk_div (term, realSyntax.zero_tm), realSyntax.zero_tm))
    | ("arith-div-total-zero-int", [term]) =>
        law_instance SmtReplayCanon.real_div_zero_law (boolSyntax.mk_eq
          (realSyntax.mk_div (intrealSyntax.mk_real_of_int term,
             realSyntax.zero_tm),
           realSyntax.zero_tm))
    | ("arith-int-div-total", [a, b]) =>
        Thm.SYM
          (Thm.MP (total_eq_ediv a b)
            (guard_thm (guard_not_zero b)))
    | ("arith-int-div-total-one", [a]) =>
        Thm.SPEC a HolSmtTheory.smt_ediv_total_one
    | ("arith-int-div-total-zero", [a]) =>
        Thm.SPEC a HolSmtTheory.smt_ediv_total_zero
    | ("arith-int-div-total-neg", [a, b]) =>
        Thm.MP (Library.law_specl ediv_total_neg_law [a, b])
          (guard_thm (intSyntax.mk_less (b, intSyntax.zero_tm)))
    | ("arith-int-mod-total", [a, b]) =>
        Thm.SYM
          (Thm.MP (total_eq_emod a b)
            (guard_thm (guard_not_zero b)))
    | ("arith-int-mod-total-one", [a]) =>
        Thm.SPEC a HolSmtTheory.smt_emod_total_one
    | ("arith-int-mod-total-zero", [a]) =>
        Thm.SPEC a HolSmtTheory.smt_emod_total_zero
    | ("arith-int-mod-total-neg", [a, b]) =>
        Thm.MP (Library.law_specl emod_total_neg_law [a, b])
          (guard_thm (intSyntax.mk_less (b, intSyntax.zero_tm)))
    | ("arith-divisible-elim", [n, t]) =>
        (divisible_elim n t handle primary as Feedback.HOL_ERR _ =>
          if shared_operands [n, t] then
            (Library.law_specl (!(divisible_elim_law ())) [n, t]
             handle Feedback.HOL_ERR _ => raise primary)
          else raise primary)
    | ("arith-mod-over-mod-1", [c, r]) =>
        let
          val guard = guard_not_zero c
          val target = boolSyntax.mk_eq
            (smt_emod_total (smt_emod_total (r, c), c),
             smt_emod_total (r, c))
        in
          guarded name guard target
            (bossLib.ASM_SIMP_TAC (bossLib.srw_ss())
              [HolSmtTheory.smt_emod_total_def,
               integerTheory.EMOD_DEF,
               integerTheory.INT_MOD_MOD])
        end
    | ("arith-mod-over-mod", args) => mod_context_add args
    | ("arith-mod-over-mod-mult", args) => mod_context_mult args
    | _ => raise ERR name "unsupported CPC RARE rewrite argument shape"
    end

  fun rare_rewrite_provenance name (located_args : located_term list)
      theorem =
    let
      fun semantic_provenance () =
        conjunction_free_semantic_provenance
          ("CPC RARE rewrite " ^ name ^
           " produced a result containing an exact conjunction")
          (Thm.concl theorem)
      fun exact_argument_or_semantic located =
        if Term.aconv (#term located) (Thm.concl theorem) then
          #provenance located
        else semantic_provenance ()
    in
      case (name, located_args) of
          ("bool-double-not-elim", [located]) =>
            let val operand = #provenance located in
              EqualityProvenance
                (ApplicationProvenance ("not",
                   [ApplicationProvenance ("not", [operand])]), operand)
            end
        | ("eq-symm", [left, right]) =>
            let
              val left_provenance = #provenance left
              val right_provenance = #provenance right
            in
              EqualityProvenance
                (EqualityProvenance
                   (left_provenance, right_provenance),
                 EqualityProvenance
                   (right_provenance, left_provenance))
            end
        | ("bool-eq-false", [located]) =>
            let val operand = #provenance located in
              EqualityProvenance
                (EqualityProvenance
                   (operand, AtomicProvenance),
                 ApplicationProvenance ("not", [operand]))
            end
        | (_, [located]) => exact_argument_or_semantic located
        | _ => semantic_provenance ()
    end

  fun arithmetic_endpoint_equality target =
    let
      val (left, right) = boolSyntax.dest_eq target
      val _ = SmtReplayCanon.is_arith_type (Term.type_of left) orelse
        raise ERR "arithmetic_endpoint_equality" "non-arithmetic endpoints"
    in
      if Term.aconv left right then Thm.REFL left
      else profile "CPC(rung:arith/endpoint_equality)"
        (SmtResource.with_resource_step_time "Arithmetic" "endpoint-equality"
          SmtReplayCanon.prove_polynomial_equality) target
      handle Conv.UNCHANGED =>
        raise ERR "arithmetic_endpoint_equality" "polynomial forms unchanged"
    end

  fun replay_aci_norm_fallback admit target =
    let
      fun reflexive () =
        boolSyntax.is_eq target andalso
        let val (left, right) = boolSyntax.dest_eq target
        in Term.aconv left right end
      fun conjunction_implication source destination =
        let
          val assumption = Thm.ASSUME source
          (* ACI normalization compares each destination leaf against the
             source collection.  This must be an indexed exact term set:
             the former linear search makes a large bit-blasted clause
             quadratic in its leaves.  [Term.compare] is alpha-aware, so a
             successful lookup is precisely the equality required by the
             kernel inference below. *)
          val leaves = ref (Redblackmap.mkDict Term.compare :
            (Term.term, Thm.thm) Redblackmap.dict)
          val seen = ref (Redblackmap.mkDict Term.compare)
          fun remember term theorem =
            case Redblackmap.peek (!leaves, term) of
              SOME _ => ()
            | NONE =>
                leaves := Redblackmap.insert (!leaves, term, theorem)
          fun collect term theorem =
            case SmtSkeletonProve.pointer_cache_peek (!seen) term of
              SOME () => ()
            | NONE =>
                (seen := SmtSkeletonProve.pointer_cache_insert
                   (!seen) term ();
                 if Term.aconv term boolSyntax.T then ()
                 else
                   case Lib.total boolSyntax.dest_conj term of
                     SOME (left, right) =>
                       (collect left (Thm.CONJUNCT1 theorem);
                        collect right (Thm.CONJUNCT2 theorem))
                   | NONE => remember term theorem)
          val _ = collect source assumption
          fun leaf_theorem term =
            case Redblackmap.peek (!leaves, term) of
              SOME theorem => theorem
            | NONE => raise ERR "aci_norm"
                "conjunction normalization changed a leaf"
          val memo = ref (Redblackmap.mkDict Term.compare)
          fun derive term =
            case SmtSkeletonProve.pointer_cache_peek (!memo) term of
              SOME theorem => theorem
            | NONE =>
                let
                  val theorem =
                    if Term.aconv term boolSyntax.T then boolTheory.TRUTH
                    else
                      case Lib.total boolSyntax.dest_conj term of
                        SOME (left, right) =>
                          Thm.CONJ (derive left) (derive right)
                      | NONE => leaf_theorem term
                  val _ = memo := SmtSkeletonProve.pointer_cache_insert
                    (!memo) term theorem
                in theorem end
        in Thm.DISCH source (derive destination) end
      fun conjunction_aci () =
        let
          val (left, right) = boolSyntax.dest_eq target
          val _ = boolSyntax.is_conj left orelse
                  boolSyntax.is_conj right orelse
                  Term.aconv left boolSyntax.T orelse
                  Term.aconv right boolSyntax.T orelse
            raise ERR "aci_norm" "not a conjunction ACI equality"
          val forward = conjunction_implication left right
          val reverse = conjunction_implication right left
        in Drule.IMP_ANTISYM_RULE forward reverse end
      fun disjunction_implication source destination =
        let
          (* Index a representative destination path for each leaf.  The
             previous [contains] search walked the destination afresh for
             every source leaf; this is the same exact ACI construction with
             linear indexing and logarithmic leaf lookup. *)
          val destination_paths = ref (Redblackmap.mkDict Term.compare :
            (Term.term, bool list) Redblackmap.dict)
          fun remember term path =
            case Redblackmap.peek (!destination_paths, term) of
              SOME _ => ()
            | NONE =>
                destination_paths := Redblackmap.insert
                  (!destination_paths, term, List.rev path)
          fun index term path =
            if Term.aconv term boolSyntax.T orelse
               Term.aconv term boolSyntax.F then ()
            else
              case Lib.total boolSyntax.dest_disj term of
                SOME (left, right) =>
                  (index left (true :: path); index right (false :: path))
              | NONE => remember term path
          val _ = index destination []
          fun from_false theorem =
            Thm.MP (Thm.SPEC destination boolTheory.FALSITY) theorem
          fun place theorem term [] = theorem
            | place theorem term (left_branch :: rest) =
                let val (left, right) = boolSyntax.dest_disj term in
                  if left_branch then
                    Thm.DISJ1 (place theorem left rest) right
                  else Thm.DISJ2 left (place theorem right rest)
                end
          fun inject theorem =
            let val leaf = Thm.concl theorem in
              if Term.aconv leaf boolSyntax.F then from_false theorem
              else if Term.aconv destination boolSyntax.T then boolTheory.TRUTH
              else
                case Redblackmap.peek (!destination_paths, leaf) of
                  SOME path => place theorem destination path
                | NONE => raise ERR "aci_norm"
                    "disjunction normalization changed a leaf"
            end
          val memo = ref (Redblackmap.mkDict Term.compare)
          fun derive term theorem =
            case SmtSkeletonProve.pointer_cache_peek (!memo) term of
              SOME result => result
            | NONE =>
                let
                  val result =
                    if Term.aconv term boolSyntax.F then from_false theorem
                    else
                      case Lib.total boolSyntax.dest_disj term of
                        SOME (left, right) =>
                          Thm.DISJ_CASES theorem
                            (derive left (Thm.ASSUME left))
                            (derive right (Thm.ASSUME right))
                      | NONE => inject theorem
                  val _ = memo := SmtSkeletonProve.pointer_cache_insert
                    (!memo) term result
                in result end
        in Thm.DISCH source (derive source (Thm.ASSUME source)) end
      fun disjunction_aci () =
        let
          val (left, right) = boolSyntax.dest_eq target
          val _ = boolSyntax.is_disj left orelse
                  boolSyntax.is_disj right orelse
                  Term.aconv left boolSyntax.F orelse
                  Term.aconv right boolSyntax.F orelse
            raise ERR "aci_norm" "not a disjunction ACI equality"
          val forward = disjunction_implication left right
          val reverse = disjunction_implication right left
        in Drule.IMP_ANTISYM_RULE forward reverse end
      fun boolean_aci () =
        conjunction_aci ()
        handle Feedback.HOL_ERR _ => disjunction_aci ()
      fun word_ac () =
        let
          val (left, right) = boolSyntax.dest_eq target
          val (left_head, left_arguments) = boolSyntax.strip_comb left
          val _ = List.length left_arguments = 2 orelse
            raise ERR "aci_norm" "not a binary word operator"
          val {Thy, Name, ...} = Term.dest_thy_const left_head
          val _ = Thy = "words" andalso
                  List.exists (fn saved => Name = saved)
                    ["word_and", "word_or", "word_xor"] orelse
            raise ERR "aci_norm" "not a word AC operator"
          (* AC abstraction also needs exact term indexing: a list makes a
             wide word expression repeatedly compare every accumulated atom.
             The structural dictionary is alpha-aware, matching the
             equivalence used by the final instantiated kernel theorem. *)
          val atoms = ref (Redblackmap.mkDict Term.compare :
            (Term.term, Term.term) Redblackmap.dict)
          fun atom term =
            case Redblackmap.peek (!atoms, term) of
              SOME variable => variable
            | NONE =>
                let
                  val variable = Term.genvar (Term.type_of term)
                  val _ = atoms := Redblackmap.insert
                    (!atoms, term, variable)
                in variable end
          fun abstract term =
            let val (head, arguments) = boolSyntax.strip_comb term in
              if Term.same_const head left_head andalso
                 List.length arguments = 2 then
                Term.list_mk_comb (head, List.map abstract arguments)
              else if wordsSyntax.is_n2w term andalso
                      numSyntax.is_numeral (Term.rand term) then term
              else atom term
            end
            handle Feedback.HOL_ERR _ => atom term
          val generic_target = boolSyntax.mk_eq
            (abstract left, abstract right)
          val _ = Redblackmap.numItems (!atoms) <= 64 orelse
            raise ERR "aci_norm" "word AC schema has too many leaves"
          val laws =
            if Name = "word_and" then
              (wordsTheory.WORD_AND_ASSOC, wordsTheory.WORD_AND_COMM)
            else if Name = "word_or" then
              (wordsTheory.WORD_OR_ASSOC, wordsTheory.WORD_OR_COMM)
            else
              (wordsTheory.WORD_XOR_ASSOC, wordsTheory.WORD_XOR_COMM)
          val generic = Drule.PART_MATCH Lib.I
              (Lib.snd laws) generic_target
            handle Feedback.HOL_ERR _ => Drule.EQT_ELIM
              (Conv.AC_CONV laws generic_target)
            handle Feedback.HOL_ERR _ => simpLib.SIMP_PROVE
              (simpLib.++ (boolSimps.bool_ss, wordsLib.WORD_UINT_MAX_ss))
              [wordsTheory.WORD_NEG_1, wordsTheory.WORD_AND_CLAUSES,
               wordsTheory.WORD_OR_CLAUSES, wordsTheory.WORD_XOR_CLAUSES]
              generic_target
            handle Feedback.HOL_ERR _ =>
              wordsLib.WORD_ARITH_PROVE generic_target
          val substitutions = List.map
            (fn (term, variable) => {redex = variable, residue = term})
            (Redblackmap.listItems (!atoms))
        in observed_inst substitutions generic end
    in
      (case CPC_AciProducer.produce_with observed_inst target of
         SOME {template,operands,theorem} =>
           retain_producer_conclusion template operands target theorem
       | NONE =>
      if reflexive () then Thm.REFL (Lib.fst (boolSyntax.dest_eq target))
      else SmtResource.or_else
        (fn () =>
          (boolean_aci ()
          handle Feedback.HOL_ERR _ => word_ac ()
          handle Feedback.HOL_ERR _ =>
            profile "CPC(rung:word/aci_norm)"
              wordsLib.WORD_ARITH_PROVE target))
        (fn () =>
          SmtResource.or_else
            (fn () =>
              profile "CPC(rung:seq/aci_norm)"
                (SmtSeqProve.seq_prove_with_admission admit) target)
            (fn () =>
              SmtResource.or_else
                (fn () =>
                  profile "CPC(rung:string/aci_norm)"
                    SmtStringProve.string_rewrite_prove target)
                (fn () =>
                  profile "CPC(rung:word/aci_norm_tautology)"
                    (tautology "aci_norm") target))))
    end

  fun replay_aci_norm_admitted admit args =
    let val target = expect_one_arg "aci_norm" args in
      if is_reglan_equiv target then SmtRegLanProve.rewrite target
      else SmtResource.or_else
        (fn () => arithmetic_endpoint_equality target)
        (fn () => replay_aci_norm_fallback admit target)
    end

  (* Bound the input tree, DAG and word widths before expanding bits.
     A decline leaves the original checked procedure available. *)
  fun try_word_proof name prove fallback target =
    let
      fun checked tm =
        let
          val admission = SmtWordGraph.new_type_admission ()
          fun admit t = SmtWordGraph.admit_primitive_type admission
            (Term.type_of t)
          val _ = SmtResource.check_nodes name
            (SmtResource.dag_nodes_up_to_with_inspector admit)
            SmtResource.max_skeleton_replay_dag_nodes tm
        in profile name prove tm end
      val result = Library.optional_fastpath name target checked target
        handle Feedback.HOL_ERR _ => NONE
             | Conv.UNCHANGED => NONE
    in case result of SOME th => th | NONE => fallback target end

  val blast_word_rewrite = try_word_proof "CPC(rung:word/blast_rewrite)"
    Library.replay_BBLAST_PROVE

  fun replay_bv_word_rewrite name args =
    let
      fun natural term = Arbint.toNat (intSyntax.int_of_term term)
      fun extract high low word =
        let
          val hi = natural high
          val lo = natural low
          val _ = Arbnum.<= (lo, hi) orelse
            raise ERR name "extraction lower bound exceeds upper bound"
        in wordsSyntax.mk_word_extract
          (numSyntax.mk_numeral hi, numSyntax.mk_numeral lo, word,
           fcpLib.index_type (Arbnum.plus1 (Arbnum.- (hi, lo)))) end
      fun literal value width = wordsSyntax.mk_word (value, width)
      val zero_int = intSyntax.zero_tm
      (* Each rewrite holds of any word operands given the literals *)
      val (operands, target) =
        case (name, args) of
          ("bv-extract-whole", [word, high]) =>
            let
              val width = fcpLib.index_to_num (wordsSyntax.dim_of word)
              val _ = natural high = Arbnum.- (width, Arbnum.one) orelse
                raise ERR name "whole extraction must preserve the width"
            in ([word], boolSyntax.mk_eq (extract high zero_int word, word))
            end
        | ("bv-extract-not", [word, low, high]) =>
            let
              val width = fcpLib.index_to_num (wordsSyntax.dim_of word)
              val _ = Arbnum.< (natural high, width) orelse
                raise ERR name "extraction exceeds the operand width"
            in ([word], boolSyntax.mk_eq
              (extract high low (wordsSyntax.mk_word_1comp word),
               wordsSyntax.mk_word_1comp (extract high low word))) end
        | ("bv-extract-concat-1", [word, prefix, upper, low, high]) =>
            let
              val _ = listSyntax.is_nil prefix orelse
                raise ERR name "unsupported nonempty concatenation prefix"
              val width = fcpLib.index_to_num (wordsSyntax.dim_of word)
              val _ = Arbnum.< (natural high, width) orelse
                raise ERR name "extraction reaches the upper concatenand"
            in ([word, upper], boolSyntax.mk_eq
              (extract high low (wordsSyntax.mk_word_concat (upper, word)),
               extract high low word)) end
        | (_, [word, amount, size, endpoint]) =>
            let
              val _ = name = "bv-shl-by-const-1" orelse
                      name = "bv-lshr-by-const-1" orelse
                raise ERR name "unsupported word rewrite"
              val shift = natural amount
              val width = fcpLib.index_to_num (wordsSyntax.dim_of word)
              val left_shift = name = "bv-shl-by-const-1"
              val _ = natural size = width andalso
                      Arbnum.< (Arbnum.zero, shift) andalso
                      Arbnum.< (shift, width) orelse
                raise ERR name "invalid constant-shift width or amount"
              val expected = if left_shift then
                  Arbnum.- (width, Arbnum.plus1 shift)
                else Arbnum.- (width, Arbnum.one)
              val _ = natural endpoint = expected orelse
                raise ERR name "incorrect constant-shift extraction endpoint"
              val shifted =
                (if left_shift then wordsSyntax.mk_word_lsl_bv
                 else wordsSyntax.mk_word_lsr_bv)
                  (word, literal shift width)
              val zeros = literal Arbnum.zero shift
              val sliced = if left_shift then
                  wordsSyntax.mk_word_concat
                    (extract endpoint zero_int word, zeros)
                else wordsSyntax.mk_word_concat
                    (zeros, extract endpoint amount word)
            in ([word], boolSyntax.mk_eq (shifted, sliced)) end
        | _ => raise ERR name "unsupported word rewrite argument shape"
      fun prove goal =
        Tactical.TAC_PROOF (([], goal),
          Tactical.THEN
            (bossLib.SIMP_TAC (bossLib.srw_ss())
               [wordsTheory.word_lsl_bv_def,
                wordsTheory.word_lsr_bv_def],
             wordsLib.WORD_DECIDE_TAC))
      (* A closed operand stays: the simplifier evaluates it, faster than
         deciding the rewrite over a variable *)
      val open_operands = List.filter
        (Library.exists_shared_subterm Term.is_var) operands
    in
      if wordsSyntax.is_word_concat (boolSyntax.rhs target) then
        schematic (blast_word_rewrite prove) open_operands target
      else schematic prove open_operands target
    end

  fun zero_word_like word = wordsSyntax.mk_word
    (Arbnum.zero, fcpLib.index_to_num (wordsSyntax.dim_of word))

  fun replay_bv_xor_duplicate args =
    case args of
      word :: _ =>
        law_instance xor_self_law (boolSyntax.mk_eq
          (wordsSyntax.mk_word_xor (word, word), zero_word_like word))
    | [] => raise ERR "bv-xor-duplicate" "expected a bit-vector argument"

  fun replay_bv_not_idemp args =
    let val word = expect_one_arg "bv-not-idemp" args in
      law_instance not_not_law (boolSyntax.mk_eq
        (wordsSyntax.mk_word_1comp (wordsSyntax.mk_word_1comp word), word))
    end

  (* ((_ zero_extend 0) x) = x, i.e. w2w x = x at x's own width. *)
  fun replay_bv_zero_extend_eliminate_0 args =
    Drule.ISPEC (expect_one_arg "bv-zero-extend-eliminate-0" args)
      wordsTheory.w2w_id

  fun replay_bv_shift_by_const_0 name shift law args =
    case args of
      word :: _ =>
        law_instance law
          (boolSyntax.mk_eq (shift (word, zero_word_like word), word))
    | [] => raise ERR name "expected a bit-vector argument"

  val replay_bv_shl_by_const_0 = replay_bv_shift_by_const_0
    "bv-shl-by-const-0" wordsSyntax.mk_word_lsl_bv lsl_zero_law

  (* The shell proof holds whenever the amount reaches the width; below it
     the equation depends on the word itself. *)
  fun replay_bv_shl_by_const_2 args =
    case args of
      word :: amount :: _ =>
        let
          val amount = numSyntax.dest_numeral
            (intSyntax.dest_injected amount)
          val width = fcpLib.index_to_num (wordsSyntax.dim_of word)
          val amount_word = wordsSyntax.mk_word (amount, width)
          val zero = wordsSyntax.mk_word (Arbnum.zero, width)
          val target = boolSyntax.mk_eq
            (wordsSyntax.mk_word_lsl_bv (word, amount_word), zero)
          fun prove target =
            Tactical.TAC_PROOF (([], target),
              bossLib.SIMP_TAC (bossLib.srw_ss())
                [wordsTheory.word_lsl_bv_def, wordsTheory.w2n_n2w,
                 wordsTheory.LSL_LIMIT])
        in
          if Arbnum.<= (width,
               Arbnum.mod (amount, Arbnum.pow (Arbnum.two, width)))
          then schematic prove [word] target
          else prove target
        end
    | _ => raise ERR "bv-shl-by-const-2"
        "expected a bit-vector and a constant shift amount"

  val replay_bv_ashr_by_const_0 = replay_bv_shift_by_const_0
    "bv-ashr-by-const-0" wordsSyntax.mk_word_asr_bv asr_zero_law

  val replay_bv_lshr_by_const_0 = replay_bv_shift_by_const_0
    "bv-lshr-by-const-0" wordsSyntax.mk_word_lsr_bv lsr_zero_law

  (* Pure word producers can close their Boolean proof on graph names.
     Mixed FP field/LET/beta producers retain their separate local adapter. *)
  fun word_compatibility_target target =
    let
      fun fp_theory thy = String.isPrefix "smtfloat" thy orelse
        thy="binary_ieee" orelse thy="machine_ieee"
      fun mixed term =
        Term.is_abs term orelse
        let val ty = Term.type_of term in
          (not (Type.is_vartype ty) andalso
           fp_theory (#Thy (Type.dest_thy_type ty))) orelse
          (Term.is_const term andalso
            let val {Thy,Name,...} = Term.dest_thy_const term in
              fp_theory Thy orelse Thy="pair" orelse
              Thy="bool" andalso Name="LET" end)
        end
    in SmtResource.contains mixed target end

  fun compact_word_target target =
    not (word_compatibility_target target) andalso
    SmtResource.contains (fn term =>
      wordsSyntax.is_word_type (Term.type_of term)) target

  (* Whether a word-typed subterm occurs in term, visiting each physical
     node once. *)
  fun mentions_word term =
    let
      val seen = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 1, plateau = 8191}
      fun visit term =
        SmtPointerTable.mark seen term andalso
        (wordsSyntax.is_word_type (Term.type_of term) orelse
         List.exists visit (SmtResource.term_children term))
    in visit term end

  (* The ripple-carry unfolding of an adder |- s = FCP i. BSUM i X Y c
     (an instance of blastTheory.BITWISE_ADD or BITWISE_SUB, or of
     HolSmtTheory.WORD_ADD_CARRY_BSUM):
       bit finish k  |- s ' k = bsum (X k) (Y k) (BCARRY k X Y c),
                     its right side rewritten by finish;
       carry n       |- BCARRY (n + 1) X Y c =
                          bcarry (X n) (Y n) (BCARRY n X Y c);
       base          |- BCARRY 0 X Y c = c. *)
  fun adder_unfolding adder width =
    let
      val (sum, blasted) = boolSyntax.dest_eq (Thm.concl adder)
      val summand = Lib.snd (Term.dest_abs (Term.rand blasted))
      val c = Term.rand summand
      val Y = Term.rand (Term.rator summand)
      val X = Term.rand (Term.rator (Term.rator summand))
      val dimension = fcpLib.DIMINDEX (Arbnum.fromInt width)
      fun carry n =
        Conv.CONV_RULE (Conv.LAND_CONV
          (Conv.RATOR_CONV (Conv.RATOR_CONV (Conv.RATOR_CONV
            (Conv.RAND_CONV numLib.REDUCE_CONV)))))
          (Drule.SPECL [numSyntax.term_of_int n, X, Y, c]
            (Thm.CONJUNCT2 blastTheory.BCARRY_def))
      fun bit finish k =
        let
          val projected = Conv.RATOR_CONV (Conv.RAND_CONV
            (Conv.REWR_CONV adder))
            (fcpSyntax.mk_fcp_index (sum, numSyntax.term_of_int k))
          val beta = Drule.PART_MATCH
            (boolSyntax.lhs o Lib.snd o boolSyntax.dest_imp)
            fcpTheory.FCP_BETA (boolSyntax.rhs (Thm.concl projected))
          val bound = Drule.EQT_ELIM (Conv.THENC
            (Conv.RAND_CONV (Conv.REWR_CONV dimension), numLib.REDUCE_CONV)
            (Lib.fst (boolSyntax.dest_imp (Thm.concl beta))))
          val bsum = Conv.CONV_RULE (Conv.RAND_CONV (Conv.THENC
            (Thm.BETA_CONV, Conv.THENC
              (Conv.REWR_CONV blastTheory.BSUM_def, finish))))
            (Thm.MP beta bound)
        in Thm.TRANS projected bsum end
      val base = Drule.SPECL [X, Y, c] (Thm.CONJUNCT1 blastTheory.BCARRY_def)
    in {bit = bit, carry = carry, base = base} end

  (* |- (x + y) ' k = bsum (x ' k) (y ' k) carry_k for each k < width.
     Each carry_k is built on carry_(k - 1), so the bit theorems share one
     linear carry chain instead of each unfolding its own. *)
  fun adder_bits x y width =
    let
      val {bit, carry, base} =
        adder_unfolding (Drule.ISPECL [x, y] blastTheory.BITWISE_ADD) width
      fun next_carry (n, previous) =
        let
          val unfolded = carry n
          val chained = Thm.TRANS unfolded (Thm.AP_TERM
            (Term.rator (boolSyntax.rhs (Thm.concl unfolded))) previous)
        in Conv.CONV_RULE (Conv.RAND_CONV
            (Conv.REWR_CONV blastTheory.bcarry_def)) chained end
      fun carries n previous acc =
        if n = width then List.rev acc
        else carries (n + 1) (next_carry (n, previous)) (previous :: acc)
      fun sum_bit (k, carry) = bit (Conv.THENC
        (Conv.RAND_CONV (Conv.REWR_CONV carry),
         Conv.REWR_CONV blastTheory.bsum_def)) k
    in
      Vector.fromList (List.map sum_bit
        (Lib.zip (List.tabulate (width, Lib.I)) (carries 0 base [])))
    end

  (* |- (!i. i < c ==> P i) <=> P (c - 1) /\ ... /\ P 0 /\ T, for a numeral
     c.  Only the bound and index numerals are reduced. *)
  fun bounded_forall_conv term =
    let
      val (_, body) = boolSyntax.dest_forall term
      val bound = boolSyntax.rand (Lib.fst (boolSyntax.dest_imp body))
      val reduce_index = Conv.THENC
        (Conv.LAND_CONV (Conv.RAND_CONV numLib.REDUCE_CONV),
         Conv.RAND_CONV (Conv.RAND_CONV numLib.REDUCE_CONV))
    in
      if Term.aconv bound numSyntax.zero_tm then
        simpLib.SIMP_CONV boolSimps.bool_ss [prim_recTheory.NOT_LESS_0] term
      else
        Conv.THENC (Conv.HO_REWR_CONV (Thm.MP
            (Thm.SPEC bound arithmeticTheory.BOUNDED_FORALL_THM)
            (Drule.EQT_ELIM (numLib.REDUCE_CONV
               (numSyntax.mk_less (numSyntax.zero_tm, bound))))),
          Conv.THENC (Conv.LAND_CONV reduce_index,
            Conv.RAND_CONV (Conv.THENC (Conv.QUANT_CONV (Conv.LAND_CONV
              (Conv.RAND_CONV numLib.REDUCE_CONV)), bounded_forall_conv))))
          term
    end

  val bool_equality = Term.inst [{redex = Type.alpha, residue = Type.bool}]
    boolSyntax.equality

  (* mk_bbterm's singleton literals, and |- (if b then 1w else 0w) ' 0 = b
     for its 1-bit singletons. *)
  val bit_one = wordsSyntax.mk_word (Arbnum.one, Arbnum.one)
  val bit_zero = wordsSyntax.mk_word (Arbnum.zero, Arbnum.one)
  (* mk_bbterm's 1-bit word of a bit b: if b then 1w else 0w *)
  fun is_singleton word =
    boolSyntax.is_cond word andalso
    Term.aconv (boolSyntax.rand (boolSyntax.rator word)) bit_one andalso
    Term.aconv (boolSyntax.rand word) bit_zero
  val singleton_variable = Term.mk_var ("b", Type.bool)
  val singleton_index = Thm.INST_TYPE
    [{redex = Type.alpha, residue = wordsSyntax.dim_of bit_one}]
    (Thm.CONJUNCT1 HolSmtTheory.WORD_SINGLETON_INDEX)

  (* |- (left = right) <=> e_(n-1) /\ ... /\ e_0 /\ T for n-bit words, from
     equation k : |- (left ' k = right ' k) <=> e_k. *)
  fun bitwise_equation left right width equation =
    let
      (* Variables for both sides keep the forall expansion from copying
         them; INST then walks only the small expanded equation. *)
      val l = Term.genvar (Term.type_of left)
      val r = Term.genvar (Term.type_of right)
      val extensional = Conv.CONV_RULE (Conv.RAND_CONV (Conv.QUANT_CONV
        (Conv.LAND_CONV (Conv.RAND_CONV (Conv.REWR_CONV
          (fcpLib.DIMINDEX (Arbnum.fromInt width)))))))
        (Drule.ISPECL [l, r] fcpTheory.CART_EQ)
      val expanded = Thm.INST [{redex = l, residue = left},
          {redex = r, residue = right}]
        (Conv.CONV_RULE (Conv.RAND_CONV bounded_forall_conv) extensional)
      fun conjunction k tail = if k = width then tail
        else conjunction (k + 1) (Thm.MK_COMB (Thm.AP_TERM
          boolSyntax.conjunction (equation k), tail))
    in Thm.TRANS expanded (conjunction 0 (Thm.REFL boolSyntax.T)) end

  (* |- (x + y = w) <=> (bsum_(n-1) <=> w ' (n - 1)) /\ ... /\
        (bsum_0 <=> w ' 0) /\ T for an n-bit addition, with the sums'
     carries shared (adder_bits).  Projecting x + y bit by bit instead
     blasts the whole adder again for every bit. *)
  fun adder_equation_conversion term =
    let
      val (left, right) = boolSyntax.dest_eq term
        handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
      val (x, y) = wordsSyntax.dest_word_add left
        handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
      (* The kernel steps below walk the operands as trees at every bit, so
         they must be small; the bit-blasted adders cvc5 emits add literals
         and variables. *)
      fun small operand =
        Option.isSome (SmtReplayImport.bounded_raw_size 64 operand)
      val _ = small x andalso small y orelse raise Conv.UNCHANGED
      val size = wordsSyntax.size_of left
        handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
      (* The result has a conjunct per bit, so a wider adder could not pass
         the word graph's DAG bound anyway. *)
      val _ = Arbnum.<= (size,
          Arbnum.fromInt SmtResource.max_skeleton_replay_dag_nodes)
        orelse raise Conv.UNCHANGED
      val width = Arbnum.toInt size
      (* DIMINDEX below proves the width only for a plain numeral type. *)
      val _ = Type.compare (wordsSyntax.dim_of left,
          fcpSyntax.mk_int_numeric_type width) = EQUAL
        orelse raise Conv.UNCHANGED
      val bits = adder_bits x y width
    in
      bitwise_equation left right width (fn k =>
        Thm.AP_THM (Thm.AP_TERM bool_equality (Vector.sub (bits, k)))
          (fcpSyntax.mk_fcp_index (right, numSyntax.term_of_int k)))
    end

  (* smt_bvudiv x y and word_mod x y, cvc5's bvudiv and bvurem *)
  val bvudiv = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_bvudiv"}
  fun is_shift word =
    wordsSyntax.is_word_lsl_bv word orelse wordsSyntax.is_word_lsr_bv word
    orelse wordsSyntax.is_word_asr_bv word
  fun is_division term =
    wordsSyntax.is_word_mod term orelse
    Term.is_comb term andalso Term.is_comb (Term.rator term) andalso
    Term.same_const bvudiv (Term.rator (Term.rator term))

  (* The gates of HolSmtTheory.WORD_BITWISE_INDEX *)
  datatype bitwise_gate = And_gate | Or_gate | Xor_gate | Not_gate
  (* COND_CONG at :bool *)
  val boolean_cond_cong = Library.specialised_law (Thm.INST_TYPE
    [{redex = Type.alpha, residue = Type.bool}] boolTheory.COND_CONG)
  (* x <<~ b, x >>>~ b and x >>~ b, the conjuncts of
     HolSmtTheory.WORD_SHIFT_BV_STAGES in that order *)
  datatype shift = Left_shift | Logical_right_shift | Arithmetic_right_shift
  (* |- word_msb (if c then y >> t else y) <=> word_msb y *)
  val asr_stage_msb = Library.specialised_law HolSmtTheory.WORD_ASR_STAGE_MSB

  (* Projection checks wiring and bitwise gates over already blasted
     operands. It treats purified arithmetic operands as opaque words
     with bit selectors. Only ArithmeticCircuit rebuilds their circuits. *)
  datatype circuit_mode = Projection | ArithmeticCircuit

  (* |- x * y = w, |- (h >< l) x = w, |- smt_bvudiv x y = w,
     |- word_mod x y = w, |- x + y = w, |- -x = w and |- x <<~ b = w
     (>>>~, >>~) for cvc5's bit-blasted multiplication, extraction,
     bvudiv, bvurem, bvadd, bvneg and shifts: w (and each operand) is
     built from bits by mk_bbterm, and w's bits are the operands' bits,
     through the shift-add circuit of cvc5's shiftAddMultiplier for a
     product (an n-ary one folded to the left), the restoring divider of
     its uDivModRec for a division, its ripple-carry adder for a sum or
     a negation and its barrel shifter for a shift.  The circuit is
     rebuilt by unfolding blastTheory.BITWISE_MUL into its ripple-carry
     stages (division_bits, sum_bits, negation_bits, shift_bits for the
     others) and checked against w's bits node by node, so the cost
     follows the circuit's distinct nodes.  Other operand shapes fail
     with HOL_ERR.
     The kernel's SPEC, INST and BETA_CONV walk the whole term they
     substitute into, so operands and circuits enter only through INST of
     small schemas over variables and through MK_COMB. *)
  fun word_circuit_equation mode target =
    let
      (* The evidence for a word comparison is a conjunction of bit
         comparisons. Other steps equate two words with the same bits. *)
      val (lhs, rhs) = boolSyntax.dest_eq target
      val comparison = boolSyntax.is_eq lhs
      val (left, right) = if comparison then boolSyntax.dest_eq lhs
                          else (lhs, rhs)
      val width = Arbnum.toInt (wordsSyntax.size_of left)
      val word_type = Term.type_of left
      val dimension_type = wordsSyntax.dim_of left
      (* Shared numerals; an extraction's operand may be wider. *)
      val numerals = Vector.tabulate (width + 1, numSyntax.term_of_int)
      fun numeral i =
        if i <= width then Vector.sub (numerals, i)
        else numSyntax.term_of_int i
      val dimensions = ref ([] : (int * Thm.thm) list)
      fun dimension n =
        case Lib.assoc1 n (!dimensions) of
          SOME (_, theorem) => theorem
        | NONE =>
            let val theorem = fcpLib.DIMINDEX (Arbnum.fromInt n)
            in dimensions := (n, theorem) :: !dimensions; theorem end
      fun less i n = Drule.EQT_ELIM
        (reduceLib.LT_CONV (numSyntax.mk_less (numeral i, numeral n)))
      (* |- i < dimindex(:n), and |- $FCP g ' i = g i at the target's
         width n. *)
      fun index_bound dimension_type n i = Drule.EQT_ELIM (Conv.THENC
        (Conv.RAND_CONV (Conv.REWR_CONV (dimension n)), reduceLib.LT_CONV)
        (numSyntax.mk_less (numeral i,
           fcpSyntax.mk_dimindex dimension_type)))
      val bounds = Array.array (width, NONE)
      fun bound i =
        case Array.sub (bounds, i) of
          SOME theorem => theorem
        | NONE =>
            let val theorem = index_bound dimension_type width i
            in Array.update (bounds, i, SOME theorem); theorem end
      (* The width of a word and its index bounds. *)
      fun word_bounds word =
        let
          val word_dimension = wordsSyntax.dim_of word
          val n = Arbnum.toInt (fcpLib.index_to_num word_dimension)
        in
          (n, if Type.compare (word_dimension, dimension_type) = EQUAL
              then bound else index_bound word_dimension n)
        end
      val fcp_beta = Thm.INST_TYPE
        [{redex = Type.alpha, residue = Type.bool},
         {redex = Type.beta, residue = dimension_type}]
        fcpTheory.FCP_BETA
      fun beta i = Thm.MP (Thm.SPEC (numeral i) fcp_beta) (bound i)
      fun conjunct 0 theorem = Thm.CONJUNCT1 theorem
        | conjunct n theorem = conjunct (n - 1) (Thm.CONJUNCT2 theorem)
      fun last_conjunct 0 theorem = theorem
        | last_conjunct n theorem = last_conjunct (n - 1)
            (Thm.CONJUNCT2 theorem)
      fun bitwise_conjunct And_gate = conjunct 0
        | bitwise_conjunct Or_gate = conjunct 1
        | bitwise_conjunct Xor_gate = conjunct 2
        | bitwise_conjunct Not_gate = last_conjunct 3
      val and_clauses = Drule.SPEC_ALL boolTheory.AND_CLAUSES
      val or_clauses = Drule.SPEC_ALL boolTheory.OR_CLAUSES
      val cond_clauses = Drule.SPEC_ALL boolTheory.COND_CLAUSES
      val xor_gates = HolSmtTheory.BSUM_BCARRY_XOR
      val singletons = HolSmtTheory.WORD_SINGLETON_INDEX
      (* bitwise_equation lists bits from high to low with a final T.
         CPC lists them from low to high. Reverse over fresh variables,
         then check the actual bit equalities against the certificate. *)
      fun ascending_bit_test tested bits =
        let
          val variables =
            List.tabulate (width, fn _ => Term.genvar Type.bool)
          val descending = boolSyntax.list_mk_conj
            (List.rev (boolSyntax.T :: variables))
          val ascending = boolSyntax.list_mk_conj variables
          val reordered = Drule.IMP_ANTISYM_RULE
            (Thm.DISCH descending (Drule.LIST_CONJ (List.drop (List.rev
               (Drule.CONJUNCTS (Thm.ASSUME descending)), 1))))
            (Thm.DISCH ascending (Drule.LIST_CONJ (List.rev
               (boolTheory.TRUTH :: Drule.CONJUNCTS
                  (Thm.ASSUME ascending)))))
          val reordered = Thm.INST (ListPair.map (fn (variable, atom) =>
              {redex = variable, residue = atom})
            (List.rev variables, boolSyntax.strip_conj
               (boolSyntax.rhs (Thm.concl tested)))) reordered
        in
          Thm.TRANS (Thm.TRANS tested reordered)
            (SmtSkeletonProve.nodewise_equality
               (boolSyntax.rhs (Thm.concl reordered)) bits)
        end
      (* Schemas over variables x, y (operands) and a, p (an adder stage's
         sum so far and partial product):
           product   |- x * y = ((0w + P_0) + P_1) + ... + P_(n-1),
                     P_k = FCP i. y ' k /\ k <= i /\ x ' (i - k);
           partial   |- P_k ' i = y ' k /\ x ' (i - k), or F for i < k;
           adder     a + p as in adder_unfolding. *)
      val x_var = Term.genvar word_type
      val y_var = Term.genvar word_type
      val a_var = Term.genvar word_type
      val p_var = Term.genvar word_type
      fun unroll term =
        if Term.aconv (Term.rand (Term.rand term)) numSyntax.zero_tm then
          Conv.REWR_CONV
            (conjunct 0 HolSmtTheory.FOLDL_COUNT_LIST) term
        else
          Conv.EVERY_CONV
            [Conv.RAND_CONV (Conv.RAND_CONV numLib.num_CONV),
             Conv.REWR_CONV
               (last_conjunct 1 HolSmtTheory.FOLDL_COUNT_LIST),
             Conv.RATOR_CONV Thm.BETA_CONV, Thm.BETA_CONV,
             Conv.LAND_CONV unroll] term
      (* An adder's stage schemas at the target's width *)
      fun unfolded adder =
        let val {bit, carry, base} = adder_unfolding adder width
        in
          {sums = Vector.tabulate (width, bit Conv.ALL_CONV),
           carries = Vector.tabulate (width, carry), base = base}
        end
      (* a + p, and -x as cvc5 negates: ~x plus 0w with carry in T *)
      val sum_schemas = Susp.delay (fn () =>
        unfolded (Drule.ISPECL [a_var, p_var] blastTheory.BITWISE_ADD))
      val negation_schemas = Susp.delay (fn () =>
        unfolded (Drule.ISPEC x_var HolSmtTheory.WORD_NEG_BSUM))
      fun build_schemas () =
        let
          val product = Thm.TRANS
            (Drule.ISPECL [x_var, y_var] wordsTheory.WORD_MULT_COMM)
            (Conv.CONV_RULE (Conv.RAND_CONV (Conv.THENC
               (Conv.RAND_CONV (Conv.RAND_CONV
                  (Conv.REWR_CONV (dimension width))), unroll)))
              (Drule.ISPECL [y_var, x_var] blastTheory.BITWISE_MUL))
          fun partial_products term k acc =
            if k = 0 then Term.rand term :: acc
            else
              let val (sum, partial) = wordsSyntax.dest_word_add term
              in partial_products sum (k - 1) (partial :: acc) end
          val partials = Vector.fromList (partial_products
            (boolSyntax.rhs (Thm.concl product)) (width - 1) [])
          fun partial k i = Conv.EVERY_CONV
            [Conv.REWR_CONV (beta i), Thm.BETA_CONV,
             Conv.RAND_CONV (Conv.LAND_CONV reduceLib.LE_CONV),
             if i < k then
               Conv.THENC
                 (Conv.RAND_CONV (Conv.REWR_CONV (conjunct 2 and_clauses)),
                  Conv.REWR_CONV (conjunct 3 and_clauses))
             else
               Conv.THENC
                 (Conv.RAND_CONV (Conv.REWR_CONV (conjunct 0 and_clauses)),
                  Conv.RAND_CONV (Conv.RAND_CONV reduceLib.SBC_CONV))]
            (fcpSyntax.mk_fcp_index (Vector.sub (partials, k), numeral i))
          val {sums, carries, base} = Susp.force sum_schemas
        in
          {product = product,
           partials = Vector.tabulate (width, fn k =>
             Vector.tabulate (width, partial k)),
           sums = sums, carries = carries, base = base}
        end
      val get_schemas = Susp.delay build_schemas
      val index = Term.rator (Term.rator
        (fcpSyntax.mk_fcp_index (x_var, numeral 0)))
      val bsum = Term.prim_mk_const {Thy = "blast", Name = "bsum"}
      val bcarry = Term.prim_mk_const {Thy = "blast", Name = "bcarry"}
      fun is_false theorem =
        Term.aconv (boolSyntax.rhs (Thm.concl theorem)) boolSyntax.F
      (* |- s = rule's right side for operator b c d, from an adder stage
         schema |- s = operator b' c' d' under theta and |- b' = b,
         |- c' = c and |- d' = d. *)
      fun gate theta operator rule schema first second third =
        let
          val theorem = Thm.TRANS (Thm.INST theta schema)
            (Thm.MK_COMB (Thm.MK_COMB (Thm.AP_TERM operator first, second),
               third))
        in
          Thm.TRANS theorem
            (Conv.REWR_CONV rule (boolSyntax.rhs (Thm.concl theorem)))
        end
      (* The carry out and the sum bits of an unfolded adder under
         theta, from its operands' and carry in's theorems. *)
      fun ripple {sums, carries, base} theta first second carry_in =
        let
          fun chain k previous acc =
            if k = width then Vector.fromList (List.rev (previous :: acc))
            else chain (k + 1)
              (gate theta bcarry (conjunct 1 xor_gates)
                (Vector.sub (carries, k)) (first k) (second k) previous)
              (previous :: acc)
          val chained =
            chain 0 (Thm.TRANS (Thm.INST theta base) carry_in) []
        in
          (Vector.sub (chained, width), fn k =>
            gate theta bsum (conjunct 0 xor_gates) (Vector.sub (sums, k))
              (first k) (second k) (Vector.sub (chained, k)))
        end
      val and_true = Conv.REWR_CONV (conjunct 0 and_clauses)
      val and_false = Conv.REWR_CONV (conjunct 2 and_clauses)
      (* |- (w << t) ' i = w ' (i - t), or F for i < t; |- (w >>> t) ' i =
         w ' (i + t), or F for i + t at or past the width; and |- (w >> t)
         ' i = w ' (i + t), or word_msb w there; from shifted, the
         definition's instance |- w << t = FCP i. ... (or >>>, >>). *)
      fun left_shift_bit shifted t i = Conv.EVERY_CONV
        [Conv.RATOR_CONV (Conv.RAND_CONV (Conv.REWR_CONV shifted)),
         Conv.REWR_CONV (beta i), Thm.BETA_CONV,
         Conv.LAND_CONV (Conv.REWR_CONV (Drule.EQT_INTRO (bound i))),
         and_true, Conv.LAND_CONV reduceLib.LE_CONV,
         if t <= i
         then Conv.THENC (and_true, Conv.RAND_CONV reduceLib.SBC_CONV)
         else and_false]
        (fcpSyntax.mk_fcp_index
          (boolSyntax.lhs (Thm.concl shifted), numeral i))
      fun right_shift_bit shifted t i = Conv.EVERY_CONV
        [Conv.RATOR_CONV (Conv.RAND_CONV (Conv.REWR_CONV shifted)),
         Conv.REWR_CONV (beta i), Thm.BETA_CONV,
         Conv.LAND_CONV (Conv.THENC
           (Conv.RAND_CONV (Conv.REWR_CONV (dimension width)),
            reduceLib.REDUCE_CONV)),
         if i + t < width
         then Conv.THENC (and_true, Conv.RAND_CONV reduceLib.REDUCE_CONV)
         else and_false]
        (fcpSyntax.mk_fcp_index
          (boolSyntax.lhs (Thm.concl shifted), numeral i))
      fun arithmetic_shift_bit shifted t i = Conv.EVERY_CONV
        [Conv.RATOR_CONV (Conv.RAND_CONV (Conv.REWR_CONV shifted)),
         Conv.REWR_CONV (beta i), Thm.BETA_CONV,
         Conv.RATOR_CONV (Conv.RATOR_CONV (Conv.RAND_CONV (Conv.THENC
           (Conv.LAND_CONV (Conv.REWR_CONV (dimension width)),
            reduceLib.REDUCE_CONV)))),
         if width <= i + t then Conv.REWR_CONV (conjunct 0 cond_clauses)
         else Conv.THENC (Conv.REWR_CONV (last_conjunct 1 cond_clauses),
           Conv.RAND_CONV reduceLib.REDUCE_CONV)]
        (fcpSyntax.mk_fcp_index
          (boolSyntax.lhs (Thm.concl shifted), numeral i))
      val conditional = Term.inst
        [{redex = Type.alpha, residue = Type.bool}] boolSyntax.conditional
      (* |- (if c then u else v) = if ~c then v else u *)
      val negated_test = Conv.REWR_CONV (Thm.SYM HolSmtTheory.COND_NEG)
      (* |- (if c then a else p) ' n = if c then a ' n else p ' n over
         variables c and n *)
      val c_var = Term.genvar Type.bool
      val n_var = Term.genvar numSyntax.num
      val conditional_index = Susp.delay (fn () => Conv.THENC
        (Conv.RATOR_CONV (Conv.REWR_CONV boolTheory.COND_RAND),
         Conv.REWR_CONV boolTheory.COND_RATOR)
        (fcpSyntax.mk_fcp_index (boolSyntax.mk_cond (c_var, a_var, p_var),
           n_var)))
      fun conditional_bit test yes no i = Thm.INST
        [{redex = c_var, residue = test}, {redex = a_var, residue = yes},
         {redex = p_var, residue = no}, {redex = n_var, residue = numeral i}]
        (Susp.force conditional_index)
      (* The ceil (log2 n) stages of cvc5's barrel shifter for n bits *)
      fun stage_count k =
        if Word.toInt (Word.<< (0w1, Word.fromInt k)) >= width then k
        else stage_count (k + 1)
      fun power k = Word.toInt (Word.<< (0w1, Word.fromInt k))
      val reduced = Conv.CONV_RULE reduceLib.REDUCE_CONV
      (* For a shift op (<<~, >>>~ or >>~) and its stage operator op',
         schemas over x_var, y_var for x op b, with 2 ** k
         reduced and n the width:
           guard   |- x op b = if b <+ n2w n then x op' (w2n b MOD 2 ** S)
                      else x op' n
           zero    |- x op' (w2n b MOD 1) = x
           steps   |- x op' (w2n b MOD 2 ** (k + 1)) = if b ' k then
                      x op' (w2n b MOD 2 ** k) op' 2 ** k
                      else x op' (w2n b MOD 2 ** k)
         over a_var:
           stages  |- (a op' 2 ** k) ' i = a ' j, F or word_msb a
         and over x_var:
           beyond  |- (x op' n) ' i = F or word_msb x
           top     |- word_msb x = x ' (n - 1). *)
      fun shift_schemas shift =
        let
          val stages = stage_count 0
          val (definition, shift_bit, select) =
            case shift of
              Left_shift =>
                (wordsTheory.word_lsl_def, left_shift_bit, conjunct 0)
            | Logical_right_shift =>
                (wordsTheory.word_lsr_def, right_shift_bit, conjunct 1)
            | Arithmetic_right_shift =>
                (wordsTheory.word_asr_def, arithmetic_shift_bit,
                 last_conjunct 2)
          val stated = Drule.ISPECL [numeral stages, x_var, y_var]
            HolSmtTheory.WORD_SHIFT_BV_STAGES
          val side = Drule.EQT_ELIM (Conv.THENC
            (Rewrite.PURE_REWRITE_CONV [dimension width],
             reduceLib.REDUCE_CONV)
            (Lib.fst (boolSyntax.dest_imp (Thm.concl stated))))
        in
          {stages = stages,
           guard = reduced (Rewrite.PURE_REWRITE_RULE [dimension width]
             (select (Thm.MP stated side))),
           zero = reduced (select (Drule.ISPECL [x_var, y_var]
             HolSmtTheory.WORD_SHIFT_STAGE_ZERO)),
           steps = Vector.tabulate (stages, fn k => reduced (select
             (Thm.MP (Drule.ISPECL [x_var, y_var, numeral k]
                HolSmtTheory.WORD_SHIFT_STAGE) (bound k)))),
           stage_bits = Vector.tabulate (stages, fn k =>
             Vector.tabulate (width, shift_bit (Drule.ISPECL
               [a_var, numSyntax.term_of_int (power k)] definition)
               (power k))),
           beyond = Vector.tabulate (width, shift_bit
             (Drule.ISPECL [x_var, numeral width] definition) width),
           top = Conv.EVERY_CONV
             [Conv.REWR_CONV wordsTheory.word_msb_def,
              Conv.RAND_CONV (Conv.THENC
                (Conv.LAND_CONV (Conv.REWR_CONV (dimension width)),
                 reduceLib.REDUCE_CONV))]
             (wordsSyntax.mk_word_msb x_var)}
        end
      val left_shifts = Susp.delay (fn () => shift_schemas Left_shift)
      val logical_right_shifts =
        Susp.delay (fn () => shift_schemas Logical_right_shift)
      val arithmetic_right_shifts =
        Susp.delay (fn () => shift_schemas Arithmetic_right_shift)
      (* Over y_var, for cvc5's b <+ n2w n with n the width:
           chain   |- b <+ n2w n <=> w2n b MOD 2 ** n < ...
           zero    |- w2n b MOD 1 < w2n (n2w n) MOD 1 <=> F
           steps   |- w2n b MOD 2 ** (k + 1) < ... <=> (b ' k <=> n2w n
                      ' k) /\ w2n b MOD 2 ** k < ... \/ ~(b ' k) /\ n2w n ' k
         and n2w n. *)
      val comparison_schemas = Susp.delay (fn () =>
        let
          val literal = wordsSyntax.mk_n2w (numeral width, dimension_type)
        in
          {chain = reduced (Thm.MP
             (Drule.ISPECL [y_var, literal, numeral width]
                HolSmtTheory.WORD_LO_STAGES)
             (Thm.SYM (dimension width))),
           zero = Conv.CONV_RULE (Conv.LAND_CONV reduceLib.REDUCE_CONV)
             (Drule.ISPECL [y_var, literal] HolSmtTheory.WORD_LO_STAGE_ZERO),
           steps = Vector.tabulate (width, fn k => reduced
             (Thm.MP (Drule.ISPECL [y_var, literal, numeral k]
                HolSmtTheory.WORD_LO_STAGE) (bound k))),
           literal = literal}
        end)
      (* |- (a @@ b) ' i = b ' i or a ' (i - m) for b of width m, over
         variables a and b, per operand and result types. *)
      val concatenations = ref ([] : ((Type.hol_type * Type.hol_type *
        Type.hol_type) * (Term.term * Term.term * Thm.thm vector)) list)
      fun concatenation (high_type, low_type, word) =
        case List.find (fn ((high, low, result), _) =>
            Type.compare (high, high_type) = EQUAL andalso
            Type.compare (low, low_type) = EQUAL andalso
            Type.compare (result, wordsSyntax.dim_of word) = EQUAL)
            (!concatenations) of
          SOME (_, rules) => rules
        | NONE =>
            let
              val high_width = Arbnum.toInt (fcpLib.index_to_num high_type)
              val low_width = Arbnum.toInt (fcpLib.index_to_num low_type)
              val word_width = high_width + low_width
              val rule = Thm.INST_TYPE
                [{redex = Type.alpha, residue = high_type},
                 {redex = Type.beta, residue = low_type},
                 {redex = Type.gamma, residue = wordsSyntax.dim_of word}]
                HolSmtTheory.WORD_CONCAT_INDEX
              val widths = Drule.EQT_ELIM (Conv.THENC
                (Rewrite.PURE_REWRITE_CONV [dimension high_width,
                   dimension low_width, dimension word_width],
                 reduceLib.REDUCE_CONV)
                (Lib.snd (boolSyntax.dest_conj (Lib.snd (boolSyntax.dest_conj
                  (Lib.fst (boolSyntax.dest_imp (Thm.concl rule))))))))
              val rule = Rewrite.PURE_REWRITE_RULE
                [dimension low_width, dimension word_width]
                (Thm.MP rule (Drule.LIST_CONJ
                  [fcpLib.FINITE (Arbnum.fromInt high_width),
                   fcpLib.FINITE (Arbnum.fromInt low_width), widths]))
              val select = Conv.RATOR_CONV (Conv.RATOR_CONV
                (Conv.RAND_CONV reduceLib.LT_CONV))
              fun selected i =
                Conv.CONV_RULE (Conv.RAND_CONV (Conv.THENC (select,
                  if i < low_width then
                    Conv.REWR_CONV (conjunct 0 cond_clauses)
                  else Conv.THENC (Conv.REWR_CONV
                    (last_conjunct 1 cond_clauses),
                    Conv.RAND_CONV reduceLib.SBC_CONV))))
                (Thm.MP (Thm.SPEC (numeral i) rule) (less i word_width))
              val rules =
                (Term.mk_var ("v", wordsSyntax.mk_word_type high_type),
                 Term.mk_var ("w", wordsSyntax.mk_word_type low_type),
                 Vector.tabulate (word_width, selected))
            in
              concatenations :=
                ((high_type, low_type, wordsSyntax.dim_of word), rules) ::
                  !concatenations;
              rules
            end
      (* project word: |- word ' i = b_i for each bit b_i of word as cvc5
         names it, one theorem per bit of word: the bits of a
         concatenation of singletons if b then 1w else 0w and of a literal
         (all bits constant), an extraction's bits of its operand, the
         circuit (in ArithmeticCircuit mode) of a product, a division,
         a sum, a negation or a shift at the target's width, a bitwise word's
         gates over its operands' bits, and word_bit i w for any other
         word w.  These match cvc5's bits only where they are w's
         selectors (mk_bbterm's name for such a word): w a variable or a
         purified term of none of the shapes above.  A purified term of
         one of those shapes, an xnor word, and an xor word recovered
         from bits ~(a = b) get bits that differ from cvc5's, and the
         comparison declines the step. *)
      val projections = ref ([] : (Term.term * Thm.thm vector) list)
      fun project word =
        case List.find (fn (projected, _) =>
            Portable.pointer_eq (projected, word)) (!projections) of
          SOME (_, bits) => bits
        | NONE =>
            let val bits = project_uncached word
            in projections := (word, bits) :: !projections; bits end
      and project_uncached word =
        if wordsSyntax.is_word_concat word then
          let
            val (high, low) = wordsSyntax.dest_word_concat word
            val high_bits = project high
            val low_bits = project low
            val low_width = Vector.length low_bits
            val (high_var, low_var, rules) = concatenation
              (wordsSyntax.dim_of high, wordsSyntax.dim_of low, word)
            val theta = [{redex = high_var, residue = high},
              {redex = low_var, residue = low}]
          in
            Vector.mapi (fn (i, rule) => Thm.TRANS (Thm.INST theta rule)
              (if i < low_width then Vector.sub (low_bits, i)
               else Vector.sub (high_bits, i - low_width))) rules
          end
        else if is_singleton word then
          Vector.fromList [Thm.INST
            [{redex = singleton_variable,
              residue = #1 (boolSyntax.dest_cond word)}] singleton_index]
        else if wordsSyntax.is_word_extract word then extract_bits word
        else if wordsSyntax.is_word_literal word then literal_bits word
        else if wordsSyntax.is_word_and word then bitwise_bits And_gate word
        else if wordsSyntax.is_word_or word then bitwise_bits Or_gate word
        else if wordsSyntax.is_word_xor word then bitwise_bits Xor_gate word
        else if wordsSyntax.is_word_1comp word then bitwise_bits Not_gate word
        else if mode = Projection then selector_bits word
        else if wordsSyntax.is_word_mul word then product_bits word
        else if wordsSyntax.is_word_add word then sum_bits word
        else if wordsSyntax.is_word_2comp word then negation_bits word
        else if is_shift word then shift_bits word
        else selector_bits word
      and selector_bits word =
        let
          val (word_width, bound) = word_bounds word
          val variable = Term.genvar (Term.type_of word)
          val rule = Drule.ISPEC variable wordsTheory.word_bit
          val theta = [{redex = variable, residue = word}]
        in
          Vector.tabulate (word_width, fn i => Thm.INST theta
            (Thm.MP (Thm.SPEC (numeral i) rule) (bound i)))
        end
      (* |- (v && w) ' i = v_i /\ w_i, and so on for ||, ?? and ~ through
         kind's conjunct of WORD_BITWISE_INDEX over variables v and w, from
         the operands' bits v_i and w_i. *)
      and bitwise_bits kind word =
        let
          val operands = Lib.snd (boolSyntax.strip_comb word)
          val operand_bits = List.map project operands
          val (word_width, bound) = word_bounds word
          val variables = [Term.genvar (Term.type_of word),
            Term.genvar (Term.type_of word)]
          val rule = Drule.ISPECL variables HolSmtTheory.WORD_BITWISE_INDEX
          (* one operand of word_1comp: v only *)
          val theta = ListPair.map (fn (variable, operand) =>
            {redex = variable, residue = operand}) (variables, operands)
          fun bit i =
            let
              val schema = bitwise_conjunct kind
                (Thm.MP (Thm.SPEC (numeral i) rule) (bound i))
              val gate =
                Lib.fst (boolSyntax.strip_comb (boolSyntax.rhs
                  (Thm.concl schema)))
            in
              Thm.TRANS (Thm.INST theta schema)
                (List.foldl (fn (bits, theorem) =>
                   Thm.MK_COMB (theorem, Vector.sub (bits, i)))
                   (Thm.REFL gate) operand_bits)
            end
        in Vector.tabulate (word_width, bit) end
      (* |- n2w k ' i = T or F: a 1-bit 1w's or any 0w's bits by a lemma,
         any other literal's by evaluating BIT i k. *)
      and literal_bits word =
        let
          val (word_width, bound) = word_bounds word
          val value = wordsSyntax.dest_word_literal word
          fun singleton lemma = Vector.fromList [Thm.INST_TYPE
            [{redex = Type.alpha, residue = wordsSyntax.dim_of word}] lemma]
        in
          if word_width = 1 andalso value = Arbnum.one then
            singleton (conjunct 1 singletons)
          else if word_width = 1 andalso value = Arbnum.zero then
            singleton (last_conjunct 2 singletons)
          else if value = Arbnum.zero then
            let
              val zero = Thm.INST_TYPE
                [{redex = Type.alpha, residue = wordsSyntax.dim_of word}]
                wordsTheory.word_0
            in
              Vector.tabulate (word_width, fn i => Drule.EQF_INTRO
                (Thm.MP (Thm.SPEC (numeral i) zero) (bound i)))
            end
          else
            Vector.tabulate (word_width, fn i =>
              Conv.CONV_RULE (Conv.RAND_CONV bossLib.EVAL)
                (Thm.MP (Drule.PART_MATCH
                   (boolSyntax.lhs o Lib.snd o boolSyntax.dest_imp)
                   wordsTheory.word_index
                   (fcpSyntax.mk_fcp_index (word, numeral i)))
                 (bound i)))
        end
      (* |- (x * y) ' i = m_i for cvc5's circuit m_i over the operand bits:
         stage k adds partial product P_k to the stage sum before it. *)
      and product_bits product =
        let
          (* The schemas are at the target's type. *)
          val _ = Type.compare (Term.type_of product, word_type) = EQUAL
            orelse raise ERR "word_circuit_equation"
              "product of another type than the target"
          val (x, y) = wordsSyntax.dest_word_mul product
          val x_bits = project x
          val y_bits = project y
          val {product = product_schema, partials, sums, carries, base} =
            Susp.force get_schemas
          val operands = [{redex = x_var, residue = x},
            {redex = y_var, residue = y}]
          val expanded = Thm.INST operands product_schema
          fun stage_sums term k acc =
            if k = 0 then term :: acc
            else stage_sums (Lib.fst (wordsSyntax.dest_word_add term))
              (k - 1) (term :: acc)
          val stages = Vector.fromList (stage_sums
            (boolSyntax.rhs (Thm.concl expanded)) (width - 1) [])
          fun partial k i =
            let
              val theorem = Thm.INST operands
                (Vector.sub (Vector.sub (partials, k), i))
            in
              if i < k then theorem
              else Thm.TRANS theorem (Thm.MK_COMB (Thm.AP_TERM
                boolSyntax.conjunction (Vector.sub (y_bits, k)),
                Vector.sub (x_bits, i - k)))
            end
          val first =
            let
              val zero_sum = Drule.ISPEC (Term.rand (Vector.sub (stages, 0)))
                (Thm.CONJUNCT2 wordsTheory.WORD_ADD_0)
            in
              Vector.tabulate (width, fn i => Thm.TRANS
                (Thm.AP_THM (Thm.AP_TERM index zero_sum) (numeral i))
                (partial 0 i))
            end
          fun stage k sum_bits =
            let
              val (sum, partial_product) =
                wordsSyntax.dest_word_add (Vector.sub (stages, k))
              val theta = [{redex = a_var, residue = sum},
                {redex = p_var, residue = partial_product}]
              val partial_bits = Vector.tabulate (width, partial k)
              (* Below stage k, the partial product and carry are F and
                 cvc5 leaves the sum bit as it is. *)
              fun stage_gate operator general unchanged schema i carry =
                let val partial = Vector.sub (partial_bits, i)
                in
                  gate theta operator
                    (if is_false partial andalso is_false carry then unchanged
                     else general)
                    schema (Vector.sub (sum_bits, i)) partial carry
                end
              fun bits i carry acc =
                let
                  val bit = stage_gate bsum (conjunct 0 xor_gates)
                    (conjunct 2 xor_gates) (Vector.sub (sums, i)) i carry
                in
                  if i + 1 = width then Vector.fromList (List.rev (bit :: acc))
                  else bits (i + 1)
                    (stage_gate bcarry (conjunct 1 xor_gates)
                      (last_conjunct 3 xor_gates) (Vector.sub (carries, i))
                      i carry)
                    (bit :: acc)
                end
            in bits 0 (Thm.INST theta base) [] end
          fun stages_from k sum_bits =
            if k = width then sum_bits
            else stages_from (k + 1) (stage k sum_bits)
          val circuit = stages_from 1 first
        in
          Vector.mapi (fn (i, bit) => Thm.TRANS
            (Thm.AP_THM (Thm.AP_TERM index expanded) (numeral i)) bit)
            circuit
        end
      (* |- (x + y) ' i = s_i and |- (-x) ' i = s_i for cvc5's
         ripple-carry adder over the operands' bits, at the target's
         width. *)
      and sum_bits sum =
        let
          val _ = Type.compare (Term.type_of sum, word_type) = EQUAL
            orelse raise ERR "word_circuit_equation"
              "sum of another type than the target"
          val (x, y) = wordsSyntax.dest_word_add sum
          val x_bits = project x
          val y_bits = project y
          val (_, bit) = ripple (Susp.force sum_schemas)
            [{redex = a_var, residue = x}, {redex = p_var, residue = y}]
            (fn i => Vector.sub (x_bits, i)) (fn i => Vector.sub (y_bits, i))
            (Thm.REFL boolSyntax.F)
        in Vector.tabulate (width, bit) end
      and negation_bits negation =
        let
          val _ = Type.compare (Term.type_of negation, word_type) = EQUAL
            orelse raise ERR "word_circuit_equation"
              "negation of another type than the target"
          val x = wordsSyntax.dest_word_2comp negation
          val schemas as {base, ...} = Susp.force negation_schemas
          (* base: |- BCARRY 0 ($' (~x)) ($' 0w) T = T *)
          val zero_word = Term.rand (Term.rand (Term.rator
            (boolSyntax.lhs (Thm.concl base))))
          val complement_bits = project (wordsSyntax.mk_word_1comp x)
          val zero_bits = project zero_word
          val (_, bit) = ripple schemas [{redex = x_var, residue = x}]
            (fn i => Vector.sub (complement_bits, i))
            (fn i => Vector.sub (zero_bits, i)) (Thm.REFL boolSyntax.T)
        in Vector.tabulate (width, bit) end
      (* |- (x <<~ b) ' i = s_i (and >>>~, >>~) for cvc5's barrel
         shifter: stage k + 1 is stage k shifted by 2 ** k where b's bit k
         is set (stage 0 is x), and the result is the last stage where
         b <+ n (cvc5's comparison chain), else F or x's sign.  The stage
         words are built by MK_COMB, each holding the one before it by
         pointer, and every bit is an instance of a schema. *)
      and shift_bits word =
        let
          val _ = Type.compare (Term.type_of word, word_type) = EQUAL
            orelse raise ERR "word_circuit_equation"
              "shift of another type than the target"
          val (x, b) = (Term.rand (Term.rator word), Term.rand word)
          val shift =
            if wordsSyntax.is_word_lsl_bv word then Left_shift
            else if wordsSyntax.is_word_asr_bv word then Arithmetic_right_shift
            else Logical_right_shift
          val {stages, guard, zero, steps, stage_bits, beyond, top} =
            Susp.force (case shift of
               Left_shift => left_shifts
             | Logical_right_shift => logical_right_shifts
             | Arithmetic_right_shift => arithmetic_right_shifts)
          val operands =
            [{redex = x_var, residue = x}, {redex = y_var, residue = b}]
          val x_bits = project x
          val b_bits = project b
          (* |- x op' (w2n b MOD 2 ** k) = stage k for k = 0, ..., S *)
          fun stage_theorems k previous acc =
            if k = stages then Vector.fromList (List.rev (previous :: acc))
            else
              let
                val step = Thm.INST operands (Vector.sub (steps, k))
                val choice = boolSyntax.rhs (Thm.concl step)
                val shifted = Lib.snd (Term.dest_comb (Term.rator choice))
              in
                stage_theorems (k + 1)
                  (Thm.TRANS step (Thm.MK_COMB (Thm.MK_COMB
                     (Thm.REFL (Term.rator (Term.rator choice)),
                      Thm.AP_THM (Thm.AP_TERM
                        (Term.rator (Term.rator shifted)) previous)
                        (Term.rand shifted)),
                     previous)))
                  (previous :: acc)
              end
          val stage_words = stage_theorems 0 (Thm.INST operands zero) []
          fun stage k =
            boolSyntax.rhs (Thm.concl (Vector.sub (stage_words, k)))
          (* |- word_msb (stage k) = x's top bit, for an arithmetic shift *)
          val sign = Thm.TRANS (Thm.INST [{redex = x_var, residue = x}] top)
            (Vector.sub (x_bits, width - 1))
          fun signs_from k previous acc =
            if k = stages then Vector.fromList (List.rev (previous :: acc))
            else
              let
                val (test, shifted, unshifted) =
                  boolSyntax.dest_cond (stage (k + 1))
              in
                signs_from (k + 1) (Thm.TRANS (Library.law_specl
                    asr_stage_msb [test, unshifted, Term.rand shifted])
                    previous)
                  (previous :: acc)
              end
          val stage_signs =
            if shift = Arithmetic_right_shift then signs_from 0 sign []
            else Vector.fromList []
          (* stage k + 1's bits from stage k's: cvc5 tests b's bit k, or,
             for a right shift where the shifted bit is in range, its
             negation with the unshifted bit first *)
          fun next_bits k bits =
            let
              val (test, shifted, unshifted) =
                boolSyntax.dest_cond (stage (k + 1))
              val schemas = Vector.sub (stage_bits, k)
              val theta = [{redex = a_var, residue = unshifted}]
              fun bit i =
                let
                  val moved = Thm.INST theta (Vector.sub (schemas, i))
                  val value = boolSyntax.rhs (Thm.concl moved)
                  val moved_bit =
                    if Term.aconv value boolSyntax.F then moved
                    else if wordsSyntax.is_word_msb value then
                      Thm.TRANS moved (Vector.sub (stage_signs, k))
                    else
                      Thm.TRANS moved (Vector.sub (bits,
                        numSyntax.int_of_term (Term.rand value)))
                  val selected = Thm.TRANS
                    (conditional_bit test shifted unshifted i)
                    (Thm.MK_COMB (Thm.MK_COMB (Thm.AP_TERM conditional
                       (Vector.sub (b_bits, k)), moved_bit),
                       Vector.sub (bits, i)))
                in
                  if shift <> Left_shift andalso i + power k < width then
                    Conv.CONV_RULE (Conv.RAND_CONV negated_test) selected
                  else selected
                end
            in Vector.tabulate (width, bit) end
          fun bits_from k bits =
            if k = stages then bits else bits_from (k + 1) (next_bits k bits)
          val last_bits = bits_from 0 x_bits
          (* |- b <+ n2w n = cvc5's chain: r_0 = ~b_0 /\ c_0, r_(k+1) =
             (b_k <=> c_k) /\ r_k \/ ~b_k /\ c_k for n's bits c_k *)
          val {chain, zero = compare_zero, steps = compare_steps, literal} =
            Susp.force comparison_schemas
          val literal_bits = project literal
          val bit_operand = [{redex = y_var, residue = b}]
          fun compared k previous =
            if k = width then previous
            else
              let
                val literal_bit = Vector.sub (literal_bits, k)
                val b_bit = Vector.sub (b_bits, k)
                val next = Thm.TRANS
                  (Thm.INST bit_operand (Vector.sub (compare_steps, k)))
                  (Thm.MK_COMB (Thm.AP_TERM boolSyntax.disjunction
                     (Thm.MK_COMB (Thm.AP_TERM boolSyntax.conjunction
                        (Thm.MK_COMB (Thm.AP_TERM bool_equality b_bit,
                           literal_bit)), previous)),
                     Thm.MK_COMB (Thm.AP_TERM boolSyntax.conjunction
                       (Thm.AP_TERM boolSyntax.negation b_bit), literal_bit)))
              in
                compared (k + 1) (if k > 0 then next
                  else Conv.CONV_RULE (Conv.RAND_CONV (Conv.THENC
                    (Conv.LAND_CONV (Conv.REWR_CONV (conjunct 3 and_clauses)),
                     Conv.REWR_CONV (conjunct 2 or_clauses)))) next)
              end
          val compare = Thm.TRANS (Thm.INST bit_operand chain)
            (compared 0 (Thm.INST bit_operand compare_zero))
          (* x op b's bits: the last stage's below n, else F or x's sign *)
          val guarded = Thm.INST operands guard
          val (below, shifted, beyond_word) =
            boolSyntax.dest_cond (boolSyntax.rhs (Thm.concl guarded))
          val last = Vector.sub (stage_words, stages)
          val x_operand = [{redex = x_var, residue = x}]
          fun bit i =
            let
              val outside = Thm.INST x_operand (Vector.sub (beyond, i))
            in
              Thm.TRANS (Thm.AP_THM (Thm.AP_TERM index guarded) (numeral i))
                (Thm.TRANS (conditional_bit below shifted beyond_word i)
                  (Thm.MK_COMB (Thm.MK_COMB (Thm.AP_TERM conditional compare,
                     Thm.TRANS (Thm.AP_THM (Thm.AP_TERM index last)
                       (numeral i)) (Vector.sub (last_bits, i))),
                     if shift = Arithmetic_right_shift
                     then Thm.TRANS outside sign else outside)))
            end
        in Vector.tabulate (width, bit) end
      (* |- ((h >< l) x) ' i = x ' (i + l), through a schema over a
         variable for x, for each bit of the extraction. *)
      and extract_bits extraction =
        let
          val (high, low, word, _) = wordsSyntax.dest_word_extract extraction
          val word_bits = project word
          val extraction_dimension = wordsSyntax.dim_of extraction
          val extraction_width =
            Arbnum.toInt (fcpLib.index_to_num extraction_dimension)
          val variable = Term.genvar (Term.type_of word)
          val rule = Drule.ISPECL [high, low, variable]
            (Thm.INST_TYPE
              [{redex = Type.beta, residue = extraction_dimension}]
              HolSmtTheory.WORD_EXTRACT_INDEX)
          fun bit i =
            let
              val instance = Thm.SPEC (numeral i) rule
              val side = Drule.EQT_ELIM (Conv.THENC
                (Rewrite.PURE_REWRITE_CONV [dimension extraction_width,
                   dimension (Vector.length word_bits)],
                 reduceLib.REDUCE_CONV)
                (Lib.fst (boolSyntax.dest_imp (Thm.concl instance))))
              val schema = Conv.CONV_RULE (Conv.RAND_CONV (Conv.RAND_CONV
                reduceLib.REDUCE_CONV)) (Thm.MP instance side)
              (* i + l, below the operand's width by the side condition *)
              val operand_index = numSyntax.int_of_term
                (Term.rand (boolSyntax.rhs (Thm.concl schema)))
            in
              Thm.TRANS (Thm.INST [{redex = variable, residue = word}] schema)
                (Vector.sub (word_bits, operand_index))
            end
        in Vector.tabulate (extraction_width, bit) end
      (* cvc5's divider (uDivModRec) for a quotient smt_bvudiv x y or
         remainder word_mod x y at the target's width: |- division ' i = d_i
         over the operands' bits.  Level j divides x >>> j by y from level
         j + 1 by HolSmtTheory.WORD_DIVMOD_STEP, under the hypothesis
         y <> 0w: it compares x >>> j with y, adds bit j of x to the
         doubled remainder of level j + 1 and compares and subtracts that
         sum r and y, the adders unfolded as blastTheory.BITWISE_LO,
         BITWISE_SUB and HolSmtTheory.WORD_ADD_CARRY_BSUM state them.  As
         cvc5's recursion, the levels end at the first x >>> j with only F
         bits, by WORD_DIVMOD_ZERO.  The top level selects the result for
         y = 0w by WORD_DIVMOD_INDEX under cvc5's zero test Z of y's bits,
         the condition of the right side's first bit, proved equal to
         y = 0w. *)
      fun division_bits division zero_test =
        let
          val (x, y) = (Term.rand (Term.rator division), Term.rand division)
          val x_bits = project x
          val y_bits = project y
          val (zero_quotient, zero_remainder) = Drule.CONJ_PAIR (Drule.UNDISCH
            (Drule.ISPEC y HolSmtTheory.WORD_DIVMOD_ZERO))
          val zero_word = boolSyntax.rhs (Thm.concl zero_quotient)
          val zero_bits = project zero_word
          (* |- (word = 0w) <=> (b_(n-1) <=> F) /\ ... /\ (b_0 <=> F) /\ T *)
          fun zero_bitwise word bits =
            bitwise_equation word zero_word width (fn i =>
              Thm.MK_COMB (Thm.AP_TERM bool_equality (Vector.sub (bits, i)),
                Vector.sub (zero_bits, i)))
          fun falses k tail = if k = width then tail
            else falses (k + 1) (Thm.CONJ (Thm.REFL boolSyntax.F) tail)
          (* The kernel's INST and SPEC walk the terms they substitute
             into without sharing, but place a residue without walking it,
             and the divisor y can be a large DAG (a product's bits).  So
             the schemas below are over y_var, and y replaces it only at
             the end, by INST of divisor. *)
          val divisor = {redex = y_var, residue = y}
          (* |- ((~) o $' y) i = ~y_i for y's bit y_i *)
          val negation = Drule.ISPECL [boolSyntax.negation,
            Term.rator (fcpSyntax.mk_fcp_index (y_var, numeral 0))]
            combinTheory.o_THM
          val negated_bits = Vector.tabulate (width, fn i => Thm.TRANS
            (Thm.INST [divisor] (Thm.SPEC (numeral i) negation))
            (Thm.AP_TERM boolSyntax.negation (Vector.sub (y_bits, i))))
          (* Schemas over a variable u for u <+ y and u - y, and over x for
             the step of x // y and word_mod x y, with r the sum of the
             doubled remainder of x >>> 1 and bit 0 of x, the bits of
             x >>> 1 and of the doubled remainder, and the adder of r. *)
          val u_var = Term.genvar word_type
          val subtraction = unfolded
            (Drule.ISPECL [u_var, y_var] blastTheory.BITWISE_SUB)
          val lower = Conv.CONV_RULE (Conv.RAND_CONV (Conv.RAND_CONV
            (Conv.RATOR_CONV (Conv.RATOR_CONV (Conv.RATOR_CONV
              (Conv.RAND_CONV (Conv.REWR_CONV (dimension width))))))))
            (Drule.ISPECL [u_var, y_var] blastTheory.BITWISE_LO)
          val stepped =
            Drule.ISPECL [x_var, y_var] HolSmtTheory.WORD_DIVMOD_STEP
          val sum = Term.rand (Lib.snd (boolSyntax.dest_imp
            (Thm.concl stepped)))
          val step = Conv.CONV_RULE
            (Conv.THENC (Conv.REWR_CONV boolTheory.LET_THM, Thm.BETA_CONV))
            (Drule.UNDISCH stepped)
          val remainders = Vector.tabulate (width, fn i =>
            Thm.MP (Thm.SPEC (numeral i) (conjunct 0 step)) (bound i))
          val quotients = Vector.tabulate (width, fn i =>
            if i = 0 then conjunct 1 step
            else Conv.CONV_RULE (Conv.RAND_CONV (Conv.RAND_CONV
                (Conv.RAND_CONV reduceLib.SBC_CONV)))
              (Thm.MP (Thm.SPEC (numeral i) (last_conjunct 2 step))
                 (Thm.CONJ (less 0 i) (bound i))))
          val (doubled_sum, increment) = wordsSyntax.dest_word_add sum
          val (doubled, zero) = wordsSyntax.dest_word_add doubled_sum
          val adder = unfolded (Drule.ISPECL
            [doubled, zero, #1 (boolSyntax.dest_cond increment)]
            HolSmtTheory.WORD_ADD_CARRY_BSUM)
          (* |- (x >>> 1) ' i = x ' (i + 1), or F for the top bit *)
          val halving = Drule.ISPECL [x_var, numeral 1]
            wordsTheory.word_lsr_def
          val halves = Vector.tabulate (width, right_shift_bit halving 1)
          (* |- (m << 1) ' i = m ' (i - 1), or F for bit 0 *)
          val doubling = Drule.ISPECL
            [Term.rand (Term.rator doubled), numeral 1]
            wordsTheory.word_lsl_def
          val doublings = Vector.tabulate (width, left_shift_bit doubling 1)
          (* |- word <+ y = ~c and |- (word - y) ' i = d_i *)
          fun compare word bits =
            let
              val theta = [{redex = u_var, residue = word}, divisor]
              val (carry, difference) = ripple subtraction theta
                (fn i => Vector.sub (bits, i))
                (fn i => Vector.sub (negated_bits, i))
                (Thm.REFL boolSyntax.T)
            in
              (Thm.TRANS (Thm.INST theta lower)
                 (Thm.AP_TERM boolSyntax.negation carry),
               difference)
            end
          fun choose test yes no =
            Thm.MK_COMB (Thm.MK_COMB (Thm.AP_TERM conditional test, yes), no)
          val false_bit = Thm.REFL boolSyntax.F
          val true_bit = Thm.REFL boolSyntax.T
          val quotient_operator =
            Term.rator (Term.rator (wordsSyntax.mk_word_div (x_var, y)))
          val remainder_operator =
            Term.rator (Term.rator (wordsSyntax.mk_word_mod (x_var, y)))
          (* y <> 0w |- (word // y) ' i = q_i and
             y <> 0w |- word_mod word y ' i = r_i *)
          fun level word bits =
            if Vector.all is_false bits then
              let
                val zero = Thm.EQ_MP (Thm.SYM (zero_bitwise word bits))
                  (falses 0 boolTheory.TRUTH)
                fun result operator zero_result =
                  let
                    val equation = Thm.TRANS
                      (Thm.AP_THM (Thm.AP_TERM operator zero) y) zero_result
                  in
                    Vector.tabulate (width, fn i => Thm.TRANS
                      (Thm.AP_THM (Thm.AP_TERM index equation) (numeral i))
                      (Vector.sub (zero_bits, i)))
                  end
              in
                (result quotient_operator zero_quotient,
                 result remainder_operator zero_remainder)
              end
            else
              let
                val theta = [{redex = x_var, residue = word}, divisor]
                val (next_quotient, next_remainder) = level
                  (wordsSyntax.mk_word_lsr (word, numeral 1))
                  (Vector.tabulate (width, fn i =>
                     let val bit = Thm.INST theta (Vector.sub (halves, i))
                     in
                       if i + 1 < width
                       then Thm.TRANS bit (Vector.sub (bits, i + 1))
                       else bit
                     end))
                val (below, _) = compare word bits
                val doubled_bits = Vector.tabulate (width, fn i =>
                  let val bit = Thm.INST theta (Vector.sub (doublings, i))
                  in
                    if i = 0 then bit
                    else Thm.TRANS bit (Vector.sub (next_remainder, i - 1))
                  end)
                val parity = choose (Thm.AP_THM (Thm.AP_TERM bool_equality
                  (Vector.sub (bits, 0))) boolSyntax.T) true_bit false_bit
                val (_, sum_bit) = ripple adder theta
                  (fn i => Vector.sub (doubled_bits, i))
                  (fn i => Vector.sub (zero_bits, i)) parity
                val sum_bits = Vector.tabulate (width, sum_bit)
                val (sum_below, difference) =
                  compare (Term.subst theta sum) sum_bits
              in
                (Vector.tabulate (width, fn i => Thm.TRANS
                   (Thm.INST theta (Vector.sub (quotients, i)))
                   (choose below false_bit
                     (if i = 0 then choose sum_below false_bit true_bit
                      else Vector.sub (next_quotient, i - 1)))),
                 Vector.tabulate (width, fn i => Thm.TRANS
                   (Thm.INST theta (Vector.sub (remainders, i)))
                   (choose below (Vector.sub (bits, i))
                     (choose sum_below (Vector.sub (sum_bits, i))
                       (difference i)))))
              end
          val (quotient, remainder) = level x x_bits
          (* |- (y = 0w) <=> Z for cvc5's zero test
             Z = (y_0 <=> F) /\ ... /\ (y_(n-1) <=> F): y's bitwise test
             reordered over variables p_i, instantiated with its conjuncts
             and checked against Z node by node. *)
          val tested = zero_bitwise y y_bits
          val is_zero = ascending_bit_test tested zero_test
          val operands = [{redex = x_var, residue = x}, divisor]
          val conditions =
            Drule.ISPECL [x_var, y_var] HolSmtTheory.WORD_DIVMOD_INDEX
          (* |- ~(y = 0w) <=> ~Z, for the step's hypothesis y <> 0w *)
          val nonzero = Thm.AP_TERM boolSyntax.negation is_zero
          val nonzero_test = boolSyntax.rhs (Thm.concl nonzero)
          val nonzero_hypothesis =
            Thm.EQ_MP (Thm.SYM nonzero) (Thm.ASSUME nonzero_test)
          val (select, zero_bit, results) =
            if wordsSyntax.is_word_mod division
            then (Thm.CONJUNCT2, fn i => Vector.sub (x_bits, i), remainder)
            else (Thm.CONJUNCT1, fn _ => true_bit, quotient)
          fun bit i =
            let
              val result = Vector.sub (results, i)
              val (zero_left, zero_right) =
                boolSyntax.dest_eq (Thm.concl (zero_bit i))
              val (left, right) = boolSyntax.dest_eq (Thm.concl result)
            in
              Thm.TRANS
                (select (Thm.INST operands
                   (Thm.MP (Thm.SPEC (numeral i) conditions) (bound i))))
                (Thm.MP (Library.law_specl boolean_cond_cong
                     [boolSyntax.lhs (Thm.concl is_zero), zero_test,
                      zero_left, zero_right, left, right])
                   (Drule.LIST_CONJ [is_zero,
                      Thm.DISCH zero_test (zero_bit i),
                      Thm.DISCH nonzero_test
                        (Drule.PROVE_HYP nonzero_hypothesis result)]))
            end
        in Vector.tabulate (width, bit) end
      val right_bits = project right
      (* A bit-blasted division's first bit tests the divisor for zero. *)
      val left_bits =
        if mode = ArithmeticCircuit andalso is_division left then
          let
            val first = boolSyntax.rhs (Thm.concl (Vector.sub (right_bits, 0)))
          in
            if boolSyntax.is_cond first
            then division_bits left (#1 (boolSyntax.dest_cond first))
            else raise ERR "word_circuit_equation" "unsupported operand shape"
          end
        else project left
      val blasted = bitwise_equation left right width (fn k =>
        Thm.MK_COMB (Thm.AP_TERM bool_equality (Vector.sub (left_bits, k)),
          Vector.sub (right_bits, k)))
      fun reflexive k tail = if k = width then tail
        else reflexive (k + 1) (Thm.CONJ (Thm.REFL
          (boolSyntax.rhs (Thm.concl (Vector.sub (right_bits, k))))) tail)
    in
      if comparison then ascending_bit_test blasted rhs
      else
        let val circuits = reflexive 0 boolTheory.TRUTH in
          Thm.EQ_MP (Thm.SYM blasted) (Thm.EQ_MP
            (SmtSkeletonProve.nodewise_equality (Thm.concl circuits)
              (boolSyntax.rhs (Thm.concl blasted))) circuits)
        end
    end

  (* Keep the parameters stable within a replay so that the bounded
     theorem cache can reuse a constructor law for different input bits. *)
  val max_constructor_inputs = 16
  val constructor_laws = ThreadCell.new (fn () =>
    NONE : (Term.term list * SmtSkeletonProve.sat_context) option)

  (* Share the fixed word simplifier's checked equalities and unchanged
     results across graph steps of this replay. A signature change drops
     the old index before the next proof. *)
  fun simplify_graph_node () =
    simpLib.SIMP_CONV
      (simpLib.++ (bossLib.srw_ss(), wordsLib.WORD_BIT_EQ_ss))
      [wordsTheory.word_compare_def]

  fun new_graph_node_normalizer () =
    let
      fun new_conversion () =
        let
          val signature_stamp = SmtSkeletonProve.cache_signature ()
          val simplify = simplify_graph_node ()
          val index = SmtResource.new_bounded_term_index_with_types
            {admit_binder=fn _ => false, intern_type=NONE}
            SmtResource.max_bv_replay_term_nodes
          val cache = SmtResource.new_key_map Int.compare Word.fromInt
          fun convert term =
            case index term of
              NONE => simplify term
            | SOME identity =>
                let
                  val result =
                    case #peek cache identity of
                      SOME saved => saved
                    | NONE =>
                        let
                          val result = SOME (simplify term)
                            handle Conv.UNCHANGED => NONE
                        in #insert cache (identity,result); result end
                in
                  case result of
                    NONE => raise Conv.UNCHANGED
                  | SOME theorem => SmtSkeletonProve.anchor_left term theorem
                end
        in (signature_stamp, convert) end
      val current = ref (new_conversion ())
    in fn () =>
      let val (signature_stamp, convert) = !current in
        if SmtSkeletonProve.cache_signature_matches signature_stamp
        then convert
        else
          let val next as (_,convert) = new_conversion ()
          in current := next; convert end
      end
    end

  val graph_node_normalizer = ThreadCell.new
    (fn () => NONE : (unit -> Conv.conv) Susp.susp option)

  datatype bv_poly_norm_rungs = Whole_ladder | Operand_schematic_rungs

  fun bv_poly_norm_rungs rungs target =
    let
      (* The legacy, compact and graph methods use the same source bound
         on this target. Save the first admission refusal for the other
         two. A recursive call on a schematic has its own admission. *)
      val word_input_refusal = ref (NONE : exn option)
      fun decline_rejected_word_input () =
        case !word_input_refusal of
          NONE => ()
        | SOME failure => raise failure
      fun operands term =
        if Term.is_comb term then #2 (boolSyntax.strip_comb term) else []
      val sharing_start = 128
      val unshared_nodes = sharing_start * sharing_start
      fun shared_below term =
        SmtPointerTable.shared_enough sharing_start operands
          {hint = SmtReplayImport.pointer_code 16, same = Portable.pointer_eq}
          [term]
      val shared = Susp.delay (fn () => shared_below target)
      val known_unshared = ref false
      fun target_shared () = not (!known_unshared) andalso Susp.force shared
      fun tree_nodes_within cap term =
        let
          fun walk ([], count) = count
            | walk (node :: pending, count) =
                if count > cap then count
                else walk (operands node @ pending, count + 1)
        in walk ([term], 0) end
      val trace_large =
        OS.Process.getEnv "HOL4_CPC_REPLAY_SHAPE" = SOME "1"
      fun shape depth term =
        if depth = 0 then "..."
        else if Term.is_var term then "var"
        else if Term.is_const term then
          let val {Thy, Name, ...} = Term.dest_thy_const term
          in Thy ^ "$" ^ Name end
        else if Term.is_comb term then
          let val (head, arguments) = boolSyntax.strip_comb term
          in
            "(" ^ shape (depth - 1) head ^
            String.concat (List.map
              (fn argument => " " ^ shape (depth - 1) argument)
              arguments) ^ ")"
          end
        else "abs"
      val _ =
        case OS.Process.getEnv "HOL4_CPC_REPLAY_SHAPE" of
          SOME "1" => Feedback.HOL_MESG ("CPCBVSHAPE " ^ shape 5 target)
        | _ => ()
      fun traced name prover argument =
        let
          val timer = if trace_large then SOME (Timer.startRealTimer ())
            else NONE
          val _ = if trace_large then
              Feedback.HOL_MESG ("CPCBVROUTE start=" ^ name)
            else ()
          val theorem = prover argument
          val _ = if trace_large then
              Feedback.HOL_MESG
                ("CPCBVROUTE done=" ^ name ^ " time=" ^
                 Time.toString (Timer.checkRealTimer (Option.valOf timer)))
            else ()
        in theorem end
      fun outcome_rung name procedure () = (name, traced name procedure ())
      fun rung name procedure =
        outcome_rung name (SmtWordGraph.Proved o procedure)
      fun clean_closed theorem =
        null (Thm.hyp theorem) andalso
        (Library.check_oracle_tags "CPC_ProofReplay" "bv_poly_norm" theorem;
         true)
      fun is_holsmt_xor term =
        let
          val (operator, arguments) = boolSyntax.strip_comb term
          val {Thy, Name, ...} = Term.dest_thy_const operator
        in Thy = "HolSmt" andalso Name = "xor" andalso
           List.length arguments = 2 end
        handle Feedback.HOL_ERR _ => false
      (* The word graph's SAT stage reads HolSmt$xor as an atom; a node
         conversion gives it the gate's meaning. *)
      fun xor_conversion term =
        if is_holsmt_xor term then Conv.REWR_CONV HolSmtTheory.xor_def term
        else raise Conv.UNCHANGED
      fun word_gate_conversion term =
        xor_conversion term
        handle Conv.UNCHANGED =>
          if wordsSyntax.is_word_compare term then
            Conv.REWR_CONV wordsTheory.word_compare_def term
          else raise Conv.UNCHANGED
      fun singleton_bit word =
        let
          val (bit, then_word, else_word) = boolSyntax.dest_cond word
          val then_value = wordsSyntax.dest_word_literal then_word
          val else_value = wordsSyntax.dest_word_literal else_word
        in
          if fcpLib.index_to_num (wordsSyntax.dim_of word) = Arbnum.one
             andalso then_value = Arbnum.one andalso
             else_value = Arbnum.zero then SOME bit
          else NONE
        end
        handle Feedback.HOL_ERR _ => NONE
      fun graph_proof prove =
        let
          val _ = decline_rejected_word_input ()
          val conversion = case !(graph_node_normalizer ()) of
              NONE => simplify_graph_node ()
            | SOME normalize => Susp.force normalize ()
        in prove conversion target end
      (* Count the same operand tree as [shared_below] while making the
         one-bit template. A replaced bit contributes its original tree. *)
      fun one_bit_abstraction stop bit_term =
        let
          val variable = Term.genvar Type.bool
          val covered = ref 0
          val stopped = ref false
          fun cover nodes =
            let val count = !covered in
              if count > unshared_nodes then ()
              else
                let val total = count + nodes in
                  covered := total;
                  if total > unshared_nodes then stopped := stop () else ()
                end
            end
          val replace_bit =
            if Term.is_comb bit_term then
              let
                val extra = Susp.delay (fn () =>
                  tree_nodes_within unshared_nodes bit_term - 1)
              in fn () => (cover (Susp.force extra); variable) end
            else fn () => variable
          fun same_bit term =
            Portable.pointer_eq (term, bit_term) orelse
            Term.aconv term bit_term
          val matches_bit =
            if Term.is_var bit_term then
              fn term => Term.is_var term andalso same_bit term
            else same_bit
          fun spine term =
            if matches_bit term then replace_bit ()
            else if Term.is_comb term then
              let val (operator, operand) = Term.dest_comb term
              in Term.mk_comb (spine operator, node operand) end
            else term
          and node term =
            if !stopped then term else (cover 1; spine term)
          val template = node target
        in
          if !stopped then NONE
          else
            (if !covered <= unshared_nodes then known_unshared := true
             else ();
             SOME (variable, template))
        end
      fun prove_one_bit_template bit_term (variable, template) =
        let
          val template_theorem = Tactical.TAC_PROOF (([], template),
            Tactical.THEN
              (Tactic.BOOL_CASES_TAC variable, bossLib.EVAL_TAC))
        in
          retain_producer_conclusion template [(variable,bit_term)] target
            (observed_inst [{redex = variable, residue = bit_term}]
              template_theorem)
        end
      fun schematic_one_bit () =
        let
          val (_, bit_equality) = boolSyntax.dest_eq target
          val (_, bit_term) = boolSyntax.dest_eq bit_equality
          fun prove template =
            SmtWordGraph.Proved
              (profile "CPC(rung:word/poly_norm_one_bit_template)"
                (prove_one_bit_template bit_term) template)
          fun graph () =
            let
              fun full () =
                graph_proof SmtWordGraph.prove_with_node_conversion_outcome
              fun compact () =
                (decline_rejected_word_input ();
                 (SmtWordGraph.prove_with_node_conversion_outcome
                   word_gate_conversion target
                  handle failure as Feedback.HOL_ERR error =>
                    if SmtResource.is_limit error andalso
                       Feedback.top_function_of error = "word-graph-input"
                    then raise failure else full ()
                       | Conv.UNCHANGED => full ()))
              val prove = if Library.no_fastpath () then full else compact
            in profile "CPC(rung:word/poly_norm_one_bit_graph)" prove () end
          fun graph_or fallback =
            graph ()
            handle Feedback.HOL_ERR _ => fallback ()
          fun whole_template () =
            prove (valOf (one_bit_abstraction (fn () => false) bit_term))
        in
          if Term.type_of bit_term = Type.bool then
            case one_bit_abstraction target_shared bit_term of
              SOME template => prove template
            | NONE => graph_or whole_template
          else if target_shared () then graph_or whole_template
          else whole_template ()
        end
      fun schematic_word_constructors () =
        let
          val (left_word, _) = boolSyntax.dest_eq target
          val _ = wordsSyntax.dim_of left_word
          (* Structural identities: equal ids exactly for terms with
             equal variables, constants and application structure.  An
             abstraction is its own identity: the pointer table answers a
             repeated object before a new id is drawn.  A node's entry also
             keeps its template once abstracted. Use deeper samples only
             when many distinct nodes have the same shallow hint. *)
          fun memo () = SmtPointerTable.memo_deepening
            {hint = SmtReplayImport.pointer_code, same = Portable.pointer_eq,
             depth = 4, initial = 31, plateau = 4093}
          val nodes = memo ()
          val atom_ids = ref (Redblackmap.mkDict Term.compare)
          (* Keyed by the operator's and the operand's identities. *)
          val application_ids = SmtPointerTable.new
            {hint = fn (operator, operand) =>
               Word.+ (Word.* (0w31, Word.fromInt operator),
                       Word.fromInt operand),
             initial = 31, plateau = Array.maxLen}
          fun same_application ((operator, operand), (operator', operand')) =
            operator = operator' andalso operand = operand'
          val next_structural_id = ref 0
          fun fresh_id () =
            let val identity = !next_structural_id
            in next_structural_id := identity + 1; identity end
          fun atom_id term =
            case Redblackmap.peek (!atom_ids, term) of
              SOME identity => identity
            | NONE =>
                let val identity = fresh_id ()
                in atom_ids := Redblackmap.insert (!atom_ids, term, identity);
                   identity end
          fun node term =
            nodes term (fn () =>
              (if Term.is_var term orelse Term.is_const term then
                 atom_id term
               else if Term.is_comb term then
                 let val (operator, operand) = Term.dest_comb term
                 in
                   SmtPointerTable.memo_with same_application
                     application_ids
                     (structural_id operator, structural_id operand) fresh_id
                 end
               else fresh_id (),
               ref (NONE : Term.term option)))
          and structural_id term = #1 (node term)
          val seen = memo ()
          (* Each bit with its structural identity, newest first. *)
          val collected = ref ([] : (int * Term.term) list)
          fun add_bit bit =
            let val identity = structural_id bit in
              if List.exists (fn (saved, _) => saved = identity)
                   (!collected) then ()
              else if List.length (!collected) = max_constructor_inputs then
                raise ERR "bv_poly_norm"
                  "word constructor schema exceeds sixteen Boolean inputs"
              else collected := (identity, bit) :: !collected
            end
          (* A bit is a conditional, so a leaf is neither a bit nor holds
             one. *)
          fun collect term =
            if Term.is_comb term then seen term (fn () =>
              case singleton_bit term of
                SOME bit => add_bit bit
              | NONE =>
                  let val (operator, operand) = Term.dest_comb term
                  in collect operator; collect operand end)
            else ()
          val constructor_source =
            case singleton_bit left_word of
              SOME condition => condition
            | NONE => left_word
          val _ = collect constructor_source
          val (identities, bits) = ListPair.unzip (List.rev (!collected))
          val _ =
            case OS.Process.getEnv "HOL4_CPC_REPLAY_SHAPE" of
              SOME "1" => Feedback.HOL_MESG
                ("CPCBVWORD1 bits=" ^ Int.toString (List.length bits))
            | _ => ()
          val _ = not (List.null bits) orelse raise ERR "bv_poly_norm"
            "word constructor schema found no Boolean constructors"
          val laws = !(constructor_laws ())
          val variables = case laws of
              NONE => List.map (fn _ => Term.genvar Type.bool) bits
            | SOME (parameters,_) => List.take (parameters,List.length bits)
          val replacements = ListPair.zipEq (identities, variables)
          fun abstract term =
            let val (identity, template) = node term in
              case !template of
                SOME result => result
              | NONE =>
                  let
                    val result =
                      case List.find (fn (saved, _) => saved = identity)
                          replacements of
                        SOME (_, variable) => variable
                      | NONE =>
                          if Term.is_comb term then
                            let val (operator, operand) = Term.dest_comb term
                            in Term.mk_comb
                              (abstract operator, abstract operand) end
                          else term
                  in template := SOME result; result end
            end
          val template = abstract target
          val template_limit = SmtResource.scaled 256
          val template_nodes = SmtResource.dag_nodes_up_to template_limit
            template
          val _ =
            case OS.Process.getEnv "HOL4_CPC_REPLAY_SHAPE" of
              SOME "1" => Feedback.HOL_MESG
                ("CPCBVWORD1 nodes=" ^ Int.toString template_nodes ^
                 " shape=" ^ shape 8 template)
            | _ => ()
          val _ = SmtResource.check_effective_limit "bv_poly_norm"
            template_limit template_nodes
          (* The graph already knows the word operations. Expose the
             additional Boolean gates directly before trying the full
             word simplifier at every node of the schema. *)
          fun simplify () =
            SmtWordGraph.prove_with_node_conversion
              (simpLib.SIMP_CONV
                (simpLib.++ (bossLib.srw_ss(), wordsLib.WORD_BIT_EQ_ss))
                [HolSmtTheory.xor_def, wordsTheory.word_compare_def]) template
          fun graph_template () =
            SmtWordGraph.prove_with_node_conversion
              word_gate_conversion template
            handle Feedback.HOL_ERR _ => simplify ()
                 | Conv.UNCHANGED => simplify ()
          fun prove_template () =
            if Library.no_fastpath () then graph_template ()
            else
              (* Constructor-only rewrites often leave a small Boolean
                 equality after checked word normalization. *)
              (let
                val normalized = SmtWordGraph.normalize_with_node_conversion
                  word_gate_conversion template
                val residue = boolSyntax.rhs (Thm.concl normalized)
                val proof = SmtSkeletonProve.propositional_prove residue
              in Thm.EQ_MP (Thm.SYM normalized) proof end
               handle Feedback.HOL_ERR _ => graph_template ()
                    | Conv.UNCHANGED => graph_template ())
          val template_theorem = case laws of
              NONE => prove_template ()
            | SOME (_,cache) => SmtSkeletonProve.cached_sat_proof
                cache template template_nodes prove_template
          val substitutions = ListPair.mapEq
            (fn (variable, bit) => {redex = variable, residue = bit})
            (variables, bits)
        in retain_producer_conclusion template
          (ListPair.zip (variables,bits)) target
          (observed_inst substitutions template_theorem) end
      fun schematic_bvite_words () =
        let
          val boolean_template = target
          fun fp_projection_conversion term =
            (SmtFpGraph.convert_word_projection term
             handle Conv.UNCHANGED =>
               let
                 val (head, arguments) = boolSyntax.strip_comb term
                 val {Thy, ...} = Term.dest_thy_const head
                 val _ = Thy = "fcp" orelse raise Conv.UNCHANGED
                 fun is_word_compare argument =
                   let
                     val (argument_head, _) =
                       boolSyntax.strip_comb argument
                     val {Thy, Name, ...} =
                       Term.dest_thy_const argument_head
                   in Thy = "words" andalso Name = "word_compare" end
                   handle Feedback.HOL_ERR _ => false
               in
                 if List.exists is_word_compare arguments then
                   Conv.REWR_CONV
                     smtfloatReplayRoundingTheory.word_compare_index term
                 else raise Conv.UNCHANGED
               end
             handle Empty => raise Conv.UNCHANGED
                  | Feedback.HOL_ERR _ => raise Conv.UNCHANGED)
          fun legacy () = let
          fun node_conversion term =
            adder_equation_conversion term
            handle Conv.UNCHANGED => fp_projection_conversion term
          val first_blast =
            SmtWordGraph.normalize_with_node_conversion
              node_conversion boolean_template
            handle failure as Feedback.HOL_ERR error =>
              (if SmtResource.is_limit error andalso
                  Feedback.top_function_of error = "word-graph-input"
               then word_input_refusal := SOME failure else ();
               raise failure)
          val first_residue = boolSyntax.rhs (Thm.concl first_blast)
          (* Words left after the first pass get a second one.  A residue
             without them is already Boolean, and the circuit below treats
             its atoms as leaves. *)
          val second_blast =
            if mentions_word first_residue then
              (SmtWordGraph.normalize_with_node_conversion
                 node_conversion first_residue
               handle Conv.UNCHANGED => Thm.REFL first_residue)
            else Thm.REFL first_residue
          val blasted = Thm.TRANS first_blast second_blast
          val blast_residue = boolSyntax.rhs (Thm.concl blasted)
          val circuit_memo = ref (Redblackmap.mkDict Term.compare)
          val circuit_substitutions =
            ref ([] : {redex : Term.term, residue : Term.term} list)
          val circuit_definitions =
            ref ([] : (Term.term * Term.term) list)
          fun circuit_variable term =
            let
              val variable = Term.genvar Type.bool
              val _ = circuit_substitutions :=
                {redex = variable, residue = term} ::
                !circuit_substitutions
            in variable end
          fun circuit_leaf term = circuit_variable term
          fun circuit term =
            case Redblackmap.peek (!circuit_memo, term) of
              SOME result => result
            | NONE =>
                let
                  fun internal skeleton =
                    let
                      val variable = circuit_variable term
                      val _ = circuit_definitions :=
                        (term, boolSyntax.mk_eq (variable, skeleton)) ::
                        !circuit_definitions
                    in variable end
                  val result =
                    if Term.aconv term boolSyntax.T orelse
                       Term.aconv term boolSyntax.F then term
                    else if boolSyntax.is_neg term then
                      internal (boolSyntax.mk_neg
                        (circuit (boolSyntax.dest_neg term)))
                    else if boolSyntax.is_conj term then
                      let val (left, right) = boolSyntax.dest_conj term
                      in internal (boolSyntax.mk_conj
                        (circuit left, circuit right)) end
                    else if boolSyntax.is_disj term then
                      let val (left, right) = boolSyntax.dest_disj term
                      in internal (boolSyntax.mk_disj
                        (circuit left, circuit right)) end
                    else if boolSyntax.is_imp term then
                      let val (left, right) = boolSyntax.dest_imp term
                      in internal (boolSyntax.mk_imp
                        (circuit left, circuit right)) end
                    else if boolSyntax.is_eq term then
                      let
                        val (left, right) = boolSyntax.dest_eq term
                      in
                        if Term.type_of left = Type.bool then
                          internal (boolSyntax.mk_eq
                            (circuit left, circuit right))
                        else circuit_leaf term
                      end
                    else if boolSyntax.is_cond term then
                      let
                        val (condition, then_term, else_term) =
                          boolSyntax.dest_cond term
                      in
                        if Term.type_of then_term = Type.bool then
                          internal (boolSyntax.mk_cond
                            (circuit condition, circuit then_term,
                             circuit else_term))
                        else circuit_leaf term
                      end
                    else if is_holsmt_xor term then
                      let
                        val (left, right) = case boolSyntax.strip_comb term of
                          (_, [left, right]) => (left, right)
                        | _ => raise Fail "malformed xor"
                      in internal (boolSyntax.mk_neg (boolSyntax.mk_eq
                        (circuit left, circuit right))) end
                    else circuit_leaf term
                  val _ = circuit_memo :=
                    Redblackmap.insert (!circuit_memo, term, result)
                in result end
          val circuit_root = circuit blast_residue
          val definitions = List.rev (!circuit_definitions)
          val circuit_goal = List.foldr
            (fn ((_, definition), body) =>
              boolSyntax.mk_imp (definition, body))
            circuit_root definitions
          (* HolSat proves that the reported assignment falsifies the
             circuit. A contradictory antecedent cannot supply a model. *)
          fun exact_model witness =
            let
              val conclusion = Thm.concl witness
              fun denies denied =
                let val goal = boolSyntax.dest_neg denied in
                  Portable.pointer_eq (goal, circuit_goal) orelse
                  Term.aconv goal circuit_goal
                end
              fun consistent [] _ = true
                | consistent (term :: rest) signs =
                    if boolSyntax.Teq term then consistent rest signs
                    else if boolSyntax.is_conj term then
                      let val (left, right) = boolSyntax.dest_conj term in
                        consistent (left :: right :: rest) signs
                      end
                    else
                      let
                        val positive = not (boolSyntax.is_neg term)
                        val variable = if positive then term
                          else boolSyntax.dest_neg term
                      in
                        Term.is_var variable andalso
                        (case Redblackmap.peek (signs, variable) of
                           SOME sign => sign = positive andalso
                             consistent rest signs
                         | NONE => consistent rest
                             (Redblackmap.insert (signs, variable, positive)))
                      end
            in
              clean_closed witness andalso
              (case Lib.total boolSyntax.dest_imp conclusion of
                 SOME (assignment, denied) => denies denied andalso
                   consistent [assignment] (Redblackmap.mkDict Term.compare)
               | NONE => denies conclusion)
            end
            handle Feedback.HOL_ERR _ => false
          (* Both lists are in reverse creation order. Each definition
             has one substitution with the same residue object. The
             remaining residues are the leaves, interned by Term.compare. *)
          fun leaves [] _ collected = collected
            | leaves ({redex = _, residue} :: rest) pending collected =
                case pending of
                  (term, _) :: more =>
                    if Portable.pointer_eq (term, residue) then
                      leaves rest more collected
                    else leaves rest pending (residue :: collected)
                | [] => leaves rest [] (residue :: collected)
          in
            case Library.capture_sat HolSatLib.SAT_PROVE circuit_goal of
              Library.Sat_counterexample (SOME witness) =>
                if clean_closed blasted andalso exact_model witness andalso
                   SmtWordGraph.independent_leaves
                     (leaves (!circuit_substitutions)
                       (!circuit_definitions) [])
                then SmtWordGraph.Refuted
                else raise ERR "bv_poly_norm" "Boolean circuit is not valid"
            | Library.Sat_counterexample NONE => Library.sat_counterexample ()
            | Library.Sat_proved circuit_theorem =>
                let
                  val instantiated_circuit =
                    observed_inst (!circuit_substitutions) circuit_theorem
                  fun discharge ((term, _), (index, theorem)) =
                    let
                      val definition_theorem =
                        if is_holsmt_xor term then
                          Conv.REWR_CONV HolSmtTheory.xor_def term
                        else Thm.REFL term
                    in (index + 1, Thm.MP theorem definition_theorem) end
                  val (_, residue_theorem) = List.foldl discharge
                    (0, instantiated_circuit) definitions
                in SmtWordGraph.Proved
                  (Thm.EQ_MP (Thm.SYM blasted) residue_theorem) end
          end
          fun circuit_path () =
            (profile_event "CPC(bvite_words:circuit)"; legacy ())
          fun compact_path () =
            (profile_event "CPC(bvite_words:compact)";
             decline_rejected_word_input ();
             SmtWordGraph.prove_with_node_conversion_outcome
              (fn term => fp_projection_conversion term
                handle Conv.UNCHANGED => xor_conversion term)
              boolean_template)
        in
          (* The circuit path goes first: with the shared word schemas it
             checks wide words about twice as fast as the compact path (a
             256-bit mask-and-add goal via cvc5: 18-22 s against 30-32 s).
             The compact path takes what the circuit path rejects, and a
             target the word graph leaves unchanged. *)
          if compact_word_target target then
            circuit_path ()
            handle Feedback.HOL_ERR _ => compact_path ()
                 | Conv.UNCHANGED => compact_path ()
          else circuit_path ()
        end
      fun schematic_bvite () =
        let
          val (left_word, _) = boolSyntax.dest_eq target
          val (condition, then_word, else_word) =
            boolSyntax.dest_cond left_word
          fun collect_word_bits term =
            case Lib.total boolSyntax.dest_cond term of
              SOME (bit, _, _) =>
                if Term.type_of term = Type.bool then collect_word_bits bit
                else [bit]
            | NONE =>
                if Term.is_comb term then
                  let val (operator, operand) = Term.dest_comb term
                  in collect_word_bits operator @ collect_word_bits operand end
                else []
          fun insert (bit, bits) =
            if List.exists (fn saved => Term.aconv saved bit) bits then bits
            else bit :: bits
          val bits = List.rev (List.foldl insert []
            (collect_word_bits condition @ collect_word_bits then_word @
             collect_word_bits else_word))
          val _ = null bits andalso
            raise ERR "bv_poly_norm" "missing bvite bit encodings"
          val _ = List.length bits <= 8 orelse
            raise ERR "bv_poly_norm"
              "bvite schema exceeds bounded Boolean case split"
          val variables = List.map (fn _ => Term.genvar Type.bool) bits
          fun replacement term pairs =
            case pairs of
              [] => NONE
            | (bit, variable) :: rest =>
                if Term.aconv term bit then SOME variable
                else replacement term rest
          fun abstract term =
            case replacement term (ListPair.zip (bits, variables)) of
              SOME variable => variable
            | NONE =>
                if Term.is_comb term then
                  let val (operator, operand) = Term.dest_comb term
                  in Term.mk_comb (abstract operator, abstract operand) end
                else term
          val template = abstract target
          val template_theorem = Tactical.TAC_PROOF (([], template),
            Tactical.THEN
              (Tactical.EVERY (List.map Tactic.BOOL_CASES_TAC variables),
               bossLib.EVAL_TAC))
          val substitutions = ListPair.mapEq
            (fn (variable, bit) => {redex = variable, residue = bit})
            (variables, bits)
        in
          retain_producer_conclusion template
            (ListPair.zip (variables,bits)) target
            (observed_inst substitutions template_theorem)
        end
      fun schematic_bvcomp () =
        let
          val (left_word, _) = boolSyntax.dest_eq target
          val (left_operand, right_operand) =
            wordsSyntax.dest_word_compare left_word
          fun word_bits term =
            case Lib.total boolSyntax.dest_cond term of
              SOME (bit, _, _) =>
                if Term.type_of term = Type.bool then [] else [bit]
            | NONE =>
                if Term.is_comb term then
                  let val (operator, operand) = Term.dest_comb term
                  in word_bits operator @ word_bits operand end
                else []
          val bits = List.map CPC_ProofParser.intern_cpc_term
            (word_bits left_operand @ word_bits right_operand)
          val _ = null bits andalso
            raise ERR "bv_poly_norm" "missing bit-vector comparison bits"
          val variables = List.map (fn _ => Term.genvar Type.bool) bits
          fun replacement term [] [] = NONE
            | replacement term (bit :: rest_bits)
                (variable :: rest_variables) =
                if Portable.pointer_eq (term, bit) orelse
                   Term.aconv term bit then SOME variable
                else replacement term rest_bits rest_variables
            | replacement _ _ _ = raise ERR "bv_poly_norm"
                "bit abstraction arity mismatch"
          fun abstract term =
            case replacement term bits variables of
              SOME variable => variable
            | NONE =>
                if Term.is_comb term then
                  let val (operator, operand) = Term.dest_comb term
                  in Term.mk_comb (abstract operator, abstract operand) end
                else term
          val template = abstract target
          val template_theorem = Tactical.TAC_PROOF (([], template),
            Tactical.THEN
              (Tactical.EVERY (List.map Tactic.BOOL_CASES_TAC variables),
               bossLib.EVAL_TAC))
          val substitutions = ListPair.mapEq
            (fn (variable, bit) => {redex = variable, residue = bit})
            (variables, bits)
        in
          retain_producer_conclusion template
            (ListPair.zip (variables,bits)) target
            (observed_inst substitutions template_theorem)
        end
      fun boolean_word_normalization () =
        let
          val normalized = simpLib.SIMP_CONV (bossLib.srw_ss())
            [HolSmtTheory.xor_def] target
            handle Conv.UNCHANGED => Thm.REFL target
          val residue = boolSyntax.rhs (Thm.concl normalized)
          (* The checked blastLib counterexample evaluates the residue
             after applying the countermodel to its variables. *)
        in
          case Library.replay_BBLAST_PROVE_outcome residue of
            Library.Sat_counterexample (SOME evaluation) =>
              if boolSyntax.Feq (boolSyntax.rhs (Thm.concl evaluation)) andalso
                 clean_closed normalized andalso clean_closed evaluation
              then SmtWordGraph.Refuted
              else raise ERR "bv_poly_norm"
                "Boolean-normalized target is not valid"
          | Library.Sat_counterexample NONE => Library.sat_counterexample ()
          | Library.Sat_proved theorem => SmtWordGraph.Proved
              (Thm.EQ_MP (Thm.SYM normalized) theorem)
        end
      fun bitblast_equivalence () =
        let
          val (word_equality, bit_conjunction) = boolSyntax.dest_eq target
          val _ = Term.type_of word_equality = Type.bool orelse
            raise ERR "bv_poly_norm" "expected a Boolean word equality"
          val word_thm = profile "CPC(rung:word/bitblast_word_arith)"
            wordsLib.WORD_ARITH_PROVE word_equality
          fun prove_bit tm = Tactical.TAC_PROOF (([], tm),
            Tactical.THEN
              (bossLib.SIMP_TAC (bossLib.srw_ss())
                 [HolSmtTheory.xor_def], tautLib.TAUT_TAC))
          fun prove_bits tm =
            let val (left, right) = boolSyntax.dest_conj tm in
              Thm.CONJ (prove_bits left) (prove_bits right)
            end handle Feedback.HOL_ERR _ => prove_bit tm
          val bits_thm = prove_bits bit_conjunction
        in
          (* Both sides of this Boolean equality have just been established.
             Build the equality through truth directly: asking Taut to expand
             the bit-blasted operands makes this otherwise constant-size CPC
             step grow prohibitively. *)
          Thm.TRANS (Drule.EQT_INTRO word_thm)
            (Thm.SYM (Drule.EQT_INTRO bits_thm))
        end
      fun schematic_word_ring () =
        SmtResource.with_resource_step_time "BitVector" "word-ring-schema"
          SmtWordProve.ring_prove target
      (* Abstract the nonconstant bits of singleton word operands and
         the witnesses of recovered words. A choice is a single operand:
         do not descend into its predicate or abstract under its binder.
         Index the whole target immediately for equality, but index only
         the left operand until the operand_bits rung admits the shape. *)
      fun abstract_operand_bits {index_target, operands} =
        let
          val index = SmtResource.new_bounded_term_index
            SmtResource.max_bv_replay_term_nodes
          fun identity term =
            case index term of
              SOME id => id
            | NONE => raise ERR "bv_poly_norm"
                "bitblast operand indexing exhausted its source budget"
          val _ = if index_target then ignore (identity target) else ()
          val atoms = ref (Redblackmap.mkDict Int.compare :
            (int, Term.term * Term.term) Redblackmap.dict)
          val seen = ref (Redblackmap.mkDict Int.compare)
          fun atom id term =
            if Option.isSome (Redblackmap.peek (!atoms, id)) then ()
            else atoms := Redblackmap.insert (!atoms, id,
              (term, Term.genvar (Term.type_of term)))
          fun collect term =
            let val id = identity term in
              if Option.isSome (Redblackmap.peek (!seen, id)) then ()
              else
                (seen := Redblackmap.insert (!seen, id, ());
                 case singleton_bit term of
                   SOME bit =>
                     if Term.aconv bit boolSyntax.T orelse
                        Term.aconv bit boolSyntax.F then ()
                     else atom (identity bit) bit
                 | NONE =>
                     if boolSyntax.is_select term then atom id term
                     else if Term.is_comb term then
                       (collect (Term.rator term); collect (Term.rand term))
                     else ())
            end
          val _ = List.app collect operands
          val atoms = !atoms
          fun all_variable_atoms () =
            Redblackmap.foldl (fn (_, (term, _), all_variables) =>
              all_variables andalso Term.is_var term) true atoms
          fun substitutions () =
            List.map (fn (_, (term, variable)) =>
              {redex = variable, residue = term}) (Redblackmap.listItems atoms)
          fun abstraction () =
            let
              val memo = ref (Redblackmap.mkDict Int.compare)
              (* The gates of a word recovered by mk_bbterm may still
                 contain HolSmt$xor outside the abstracted bits. *)
              val has_xor = ref false
              fun abstract term =
                let val id = identity term in
                  case Redblackmap.peek (atoms, id) of
                    SOME (_, variable) => variable
                  | NONE =>
                      case Redblackmap.peek (!memo, id) of
                        SOME result => result
                      | NONE =>
                          let
                            val _ = if is_holsmt_xor term then has_xor := true
                              else ()
                            val result =
                              if Term.is_comb term then Term.mk_comb
                                (abstract (Term.rator term),
                                 abstract (Term.rand term))
                              else if Term.is_abs term then
                                raise ERR "bv_poly_norm"
                                  "binder in bitblast equality circuit"
                              else term
                            val _ = memo := Redblackmap.insert
                              (!memo, id, result)
                          in result end
                end
              val schematic = abstract target
            in {schematic = schematic, xor = !has_xor} end
        in
          {abstraction = abstraction, substitutions = substitutions,
           all_variable_atoms = all_variable_atoms}
        end
      fun bitblast_equality_circuit () =
        let
          val (word_equality, bits) = boolSyntax.dest_eq target
          val (left, right) = boolSyntax.dest_eq word_equality
          val _ = wordsSyntax.is_word_type (Term.type_of left) andalso
                  boolSyntax.is_conj bits orelse
            raise ERR "bv_poly_norm" "not a bitblasted word equality"
          (* The bit values are arbitrary.  Prove only their constructor
             equation, then restore the shared carry circuits by kernel INST. *)
          val {abstraction, substitutions, all_variable_atoms} =
            abstract_operand_bits
              {index_target = true, operands = [left, right]}
          val {schematic, xor} = abstraction ()
          val result =
            if xor then
              SmtWordGraph.prove_with_node_conversion_outcome xor_conversion
                schematic
            else SmtWordGraph.prove_outcome schematic
        in
          case result of
            SmtWordGraph.Proved theorem =>
              SmtWordGraph.Proved (Thm.INST (substitutions ()) theorem)
          | SmtWordGraph.Refuted =>
              (* The structural index merges equal source variables, and
                 abstract replaces all their occurrences. Restoring such
                 atoms is a renaming. Other residues can constrain the
                 schematic variables' values. *)
              if all_variable_atoms ()
              then SmtWordGraph.Refuted
              else raise ERR "bv_poly_norm"
                "bitblast equality circuit is not valid"
        end
      fun word_arithmetic () = wordsLib.WORD_ARITH_PROVE target
      fun boolean_cases () =
        let
          val variables = List.filter
            (fn variable => Term.type_of variable = Type.bool)
            (Term.free_vars target)
        in
          Tactical.TAC_PROOF (([], target), Tactical.THEN
            (Tactical.EVERY (List.map Tactic.BOOL_CASES_TAC variables),
             bossLib.EVAL_TAC))
        end
      (* Products, divisions, sums, negations and shifts take the circuit
         before schematic_bvite_words, which blasts each of their bits
         separately; extractions only after it declines.  A bit-blast
         step's right side is mk_bbterm's word: a variable, a literal, or
         concatenations of singletons if b then 1w else 0w.  cvc5 keeps
         the constants in its gates (and b false, say), so each bit of a
         product's, division's, sum's, negation's or shift's circuit is a
         gate, never a bare selector or a constant, and their right side
         is a singleton or a concatenation (is_circuit): with a variable
         or a literal there, as in x <<~ 0w = x, they skip the rung.
         Other shapes skip it too, all before its profile timers. *)
      fun is_blasted word =
        Term.is_var word orelse wordsSyntax.is_word_literal word orelse
        is_singleton word orelse
        (wordsSyntax.is_word_concat word andalso
         let val (high, low) = wordsSyntax.dest_word_concat word
         in is_blasted high andalso is_blasted low end)
      fun is_circuit word =
        is_singleton word orelse
        (wordsSyntax.is_word_concat word andalso is_blasted word)
      fun word_circuit is_shape is_right () =
        let val (left, right) = boolSyntax.dest_eq target
        in
          if is_shape left andalso is_right right then
            profile "CPC(rung:word/poly_norm_word_circuit)"
              (word_circuit_equation ArithmeticCircuit) target
          else raise ERR "bv_poly_norm" "not a word circuit of this shape"
        end
      fun schematic_circuit () =
        outcome_rung "schematic_bvite_words"
          (profile "CPC(rung:word/poly_norm_schematic_bvite_words)"
            schematic_bvite_words) ()
      (* Try the circuit over variables for the operand bits. These bits
         can be dependent in the source, so a schematic countermodel
         only declines this rung. *)
      fun operand_bits () =
        let
          val (left, right) = boolSyntax.dest_eq target
          val _ = not (boolSyntax.is_eq left) andalso
            (Term.type_of right = Type.bool orelse is_blasted right)
            orelse raise ERR "bv_poly_norm" "not a bit-blast step"
          val {abstraction, substitutions, all_variable_atoms} =
            abstract_operand_bits {index_target = false, operands = [left]}
          val _ = not (all_variable_atoms ()) orelse
            raise ERR "bv_poly_norm" "no operand circuit bits"
          val {schematic, ...} = abstraction ()
        in
          case #2 (bv_poly_norm_rungs Operand_schematic_rungs schematic) of
            SmtWordGraph.Proved theorem => Thm.INST (substitutions ()) theorem
          | SmtWordGraph.Refuted =>
              raise ERR "bv_poly_norm" "operand circuit schematic is not valid"
        end
      fun trailing () =
      rung "word_circuit"
        (word_circuit wordsSyntax.is_word_extract is_blasted) ()
      handle Feedback.HOL_ERR _ =>
      rung "operand_bits" (profile "CPC(rung:word/poly_norm_operand_bits)"
        operand_bits) ()
      handle Feedback.HOL_ERR _ =>
      rung "schematic_bvcomp"
        (profile "CPC(rung:word/poly_norm_schematic_bvcomp)"
          schematic_bvcomp) ()
      handle Feedback.HOL_ERR _ =>
      rung "graph" (profile "CPC(rung:word/poly_norm_graph)"
        (fn () => graph_proof SmtWordGraph.prove_with_node_conversion)) ()
      handle Feedback.HOL_ERR _ =>
      outcome_rung "boolean_word"
        (profile "CPC(rung:word/poly_norm_boolean_word)"
          boolean_word_normalization) ()
      handle Feedback.HOL_ERR _ =>
      rung "bitblast_equivalence"
        (profile "CPC(rung:word/bitblast_equivalence)"
          bitblast_equivalence) ()
      handle Feedback.HOL_ERR _ =>
      rung "arith" (profile "CPC(rung:word/poly_norm_arith)"
        word_arithmetic) ()
      handle Feedback.HOL_ERR _ =>
      rung "boolean_cases"
        (profile "CPC(rung:word/poly_norm_boolean_cases)"
          boolean_cases) ()
      handle Feedback.HOL_ERR _ =>
      ("full_simp", SmtWordGraph.Proved
        (profile "CPC(rung:word/poly_norm_full_simp)" Tactical.TAC_PROOF
          (([], target),
           Tactical.THEN
             (bossLib.FULL_SIMP_TAC
                (simpLib.++ (simpLib.++ (simpLib.++
                  (bossLib.list_ss, boolSimps.COND_elim_ss), wordsLib.WORD_ss),
                 wordsLib.WORD_BIT_EQ_ss)) [boolTheory.EQ_SYM_EQ],
              tautLib.TAUT_TAC))))
      fun word_bvite () =
        rung "schematic_bvite"
          (profile "CPC(rung:word/poly_norm_schematic_bvite)"
            schematic_bvite) ()
      fun word_ring () =
        rung "schematic_word_ring"
          (profile "CPC(rung:word/poly_norm_schematic_word_ring)"
            schematic_word_ring) ()
      fun circuit () =
        rung "word_circuit" (word_circuit (fn word =>
          wordsSyntax.is_word_mul word orelse is_division word orelse
          wordsSyntax.is_word_add word orelse
          wordsSyntax.is_word_2comp word orelse is_shift word) is_circuit) ()
      fun first_word () =
        SOME (circuit ())
        handle Feedback.HOL_ERR _ =>
          (SOME (schematic_circuit ()) handle Feedback.HOL_ERR _ => NONE)
      fun retry [] fallback = fallback ()
        | retry (rung :: rest) fallback =
            rung () handle Feedback.HOL_ERR _ => retry rest fallback
      (* Keep both tree methods available after the word methods decline. *)
      fun after_tree [] =
            (case first_word () of SOME result => result | NONE => trailing ())
        | after_tree postponed =
            (case (first_word () handle Conv.UNCHANGED =>
                     SOME (retry postponed (fn () => raise Conv.UNCHANGED))) of
               SOME result => result
             | NONE => retry postponed trailing)
      fun ring_case postponed =
        word_ring () handle Feedback.HOL_ERR _ => after_tree postponed
      fun tree_cases () =
        let
          val defer =
            case Lib.total boolSyntax.dest_eq target of
              SOME (left, _) =>
                if boolSyntax.is_cond left then target_shared () else false
            | NONE => false
        in
          if defer then ring_case [word_bvite]
          else (word_bvite () handle Feedback.HOL_ERR _ => ring_case [])
        end
      fun whole_ladder () =
      outcome_rung "bitblast_equality_circuit" bitblast_equality_circuit ()
      handle Feedback.HOL_ERR _ =>
      outcome_rung "schematic_one_bit"
        (profile "CPC(rung:word/poly_norm_schematic_one_bit)"
          schematic_one_bit) ()
      handle Feedback.HOL_ERR _ =>
      rung "schematic_word_constructors"
        (profile "CPC(rung:word/poly_norm_schematic_word_constructors)"
          schematic_word_constructors) ()
      handle Feedback.HOL_ERR _ =>
      tree_cases ()
    in
      case rungs of
        Operand_schematic_rungs => schematic_circuit ()
      | Whole_ladder => whole_ladder ()
    end

  fun replay_bv_poly_norm args =
    case bv_poly_norm_rungs Whole_ladder
        (expect_one_arg "bv_poly_norm" args) of
      (_, SmtWordGraph.Proved theorem) => theorem
    | (name, SmtWordGraph.Refuted) =>
        raise ERR "bv_poly_norm" (name ^ " refuted the target")

  fun is_word_projection word =
    wordsSyntax.is_word_concat word orelse wordsSyntax.is_word_extract word
    orelse wordsSyntax.is_word_and word orelse wordsSyntax.is_word_or word
    orelse wordsSyntax.is_word_xor word orelse wordsSyntax.is_word_1comp word

  (* mk_bbterm may already have recovered the exact word. Otherwise
     check the projected bits of the two operands against one another
     or against the certificate's explicit bit comparisons. *)
  fun replay_bv_bitblast_step args =
    let
      val target = expect_one_arg "bv_bitblast_step" args
      val (left, right) = boolSyntax.dest_eq target
      fun fallback tm = replay_bv_poly_norm [tm]
    in
      Thm.ALPHA left right
      handle Feedback.HOL_ERR _ =>
        if boolSyntax.is_eq left orelse is_word_projection left then
          try_word_proof "CPC(rung:word/project_bits)"
            (word_circuit_equation Projection) fallback target
        else fallback target
    end

  fun replay_bv_bitwise_slicing args =
    let
      val target = expect_one_arg "bv-bitwise-slicing" args
      val (left, right) = boolSyntax.dest_eq target
      val atoms = ref (Redblackmap.mkDict Term.compare :
        (Term.term, Term.term) Redblackmap.dict)
      fun atom term =
        case Redblackmap.peek (!atoms, term) of
          SOME variable => variable
        | NONE =>
            let
              val variable = Term.genvar (Term.type_of term)
              val _ = atoms := Redblackmap.insert (!atoms, term, variable)
            in variable end
      fun abstract term =
        if not (wordsSyntax.is_word_type (Term.type_of term)) then term
        else if wordsSyntax.is_n2w term andalso
                numSyntax.is_numeral (Term.rand term) then term
        else if is_word_projection term then
          let val (head, operands) = boolSyntax.strip_comb term
          in Term.list_mk_comb (head, List.map abstract operands) end
        else atom term
      (* Slicing is independent of the arithmetic producing each operand.
         Keep that arithmetic schematic rather than expanding its bit circuit. *)
      val schematic = boolSyntax.mk_eq (abstract left, abstract right)
      val theorem = blast_word_rewrite
        (fn tm => replay_bv_poly_norm [tm]) schematic
      val substitutions = List.map
        (fn (term, variable) => {redex = variable, residue = term})
        (Redblackmap.listItems (!atoms))
    in Thm.INST substitutions theorem end

  fun replay_quant_unused_vars args =
    let val target = expect_one_arg "quant-unused-vars" args in
      Tactical.TAC_PROOF (([], target),
        bossLib.SIMP_TAC (bossLib.srw_ss()) [])
    end

  fun replay_quant_dt_split args =
    let
      val target = expect_one_arg "quant-dt-split" args
      val (left, right) = boolSyntax.dest_eq target
      val (variable, _) = boolSyntax.dest_forall left
      val constructors =
        SmtDatatypeProve.constructors_of (Term.type_of variable)
      (* A nullary constructor's body may itself be a conjunction. *)
      val cases = Drule.CONJ_LIST (List.length constructors)
        (Thm.ASSUME right)
      val accept_left = Tactic.MATCH_ACCEPT_TAC (Thm.ASSUME left)
      val forward = Thm.DISCH left
        (Drule.LIST_CONJ (List.map
          (fn branch => Tactical.TAC_PROOF (([left], Thm.concl branch),
            accept_left)) cases))
      val backward = Thm.DISCH right
        (Tactical.TAC_PROOF (([right], left),
          Tactical.THEN
            (Tactic.X_GEN_TAC variable,
             Tactical.THEN
               (Tactic.FULL_STRUCT_CASES_TAC
                  (Drule.ISPEC variable
                    (TypeBase.nchotomy_of (Term.type_of variable))),
                Tactical.FIRST (List.map Tactic.MATCH_ACCEPT_TAC cases)))))
    in
      Drule.IMP_ANTISYM_RULE forward backward
    end

  (* cvc5's quant-miniscope-or: (!X. F1 \/ ... \/ Fn) = G1 \/ ... \/ Gn,
     where Gi is !Xi. Fi (Fi when Xi is empty), the Xi disjoint and in X's
     order.  Peel the disjuncts off in order with LIST_FORALL_OR_CONV, so
     each step only splits the binders and never rewrites inside a Fi. *)
  fun replay_quant_miniscope_or target =
    let
      val name = "quant-miniscope-or"
      val (source, result) = boolSyntax.dest_eq target
      val align = CPC_ProofParser.align_cpc_binders
      fun peel term goal =
        case Lib.total (align term) goal of
          SOME proof => proof
        | NONE =>
            let
              val (goal_head, goal_rest) = boolSyntax.dest_disj goal
                handle Feedback.HOL_ERR _ =>
                  raise ERR name "result has fewer disjuncts than the source"
              val split = Conv.QCONV Conv.LIST_FORALL_OR_CONV term
              val (head, rest) =
                boolSyntax.dest_disj (boolSyntax.rhs (Thm.concl split))
                handle Feedback.HOL_ERR _ =>
                  raise ERR name "source binders are shared between disjuncts"
            in
              Thm.TRANS split (Thm.MK_COMB
                (Thm.AP_TERM boolSyntax.disjunction (align head goal_head),
                 peel rest goal_rest))
            end
      val proved = peel source result
    in
      Thm.EQ_MP (Thm.ALPHA (Thm.concl proved) target) proved
    end

  fun replay_quant_rewrite name (located_args : located_term list) =
    let
      val target = expect_one_arg name (List.map #term located_args)
    in
      if name = "quant_var_reordering" then
        let
          val (lhs, rhs) = boolSyntax.dest_eq target
          val count =
            case located_args of
              [{provenance = EqualityProvenance
                (BinderBlockProvenance ("forall", left, _),
                 BinderBlockProvenance ("forall", right, _)), ...}] =>
                if left = right andalso left > 0 then left
                else raise ERR name "quantifier block sizes do not match"
            | _ => raise ERR name "expected exact FORALL block provenance"
          fun strip 0 term = ([], term)
            | strip n term =
                let
                  val (variable, body) = boolSyntax.dest_forall term
                  val (variables, rest) = strip (n - 1) body
                in (variable :: variables, rest) end
          val (left_vars, left_body) = strip count lhs
          val (right_vars, right_body) = strip count rhs
          val _ = Term.aconv left_body right_body andalso
            HOLset.equal (HOLset.fromList Term.compare left_vars,
              HOLset.fromList Term.compare right_vars) orelse
            raise ERR name "expected a permutation of the same binders"
          val forward = Thm.DISCH lhs
            (Thm.GENL right_vars (Drule.SPECL left_vars (Thm.ASSUME lhs)))
          val backward = Thm.DISCH rhs
            (Thm.GENL left_vars (Drule.SPECL right_vars (Thm.ASSUME rhs)))
        in Drule.IMP_ANTISYM_RULE forward backward end
      else if name = "quant-merge-prenex" then
        let val (lhs, rhs) = boolSyntax.dest_eq target
        in Thm.ALPHA lhs rhs end
      else if name = "quant-miniscope-and" then
        let
          val (left, right) = boolSyntax.dest_eq target
          val normalize = Conv.QCONV (simpLib.SIMP_CONV bossLib.bool_ss
            [boolTheory.FORALL_AND_THM])
          val left_eq = normalize left
          val right_eq = normalize right
          fun result proof = boolSyntax.rhs (Thm.concl proof)
          val bridge = CPC_ProofParser.align_cpc_binders
            (result left_eq) (result right_eq)
        in Thm.TRANS left_eq (Thm.TRANS bridge (Thm.SYM right_eq)) end
      else if name = "quant-miniscope-or" then
        replay_quant_miniscope_or target
      else if name = "quant-var-elim-eq" then
        Tactical.TAC_PROOF (([], target),
          bossLib.SIMP_TAC bossLib.bool_ss
            [Conv.GSYM boolTheory.IMP_DISJ_THM,
             boolTheory.UNWIND_FORALL_THM1,
             boolTheory.UNWIND_FORALL_THM2])
      else Tactical.TAC_PROOF (([], target),
        bossLib.SIMP_TAC (bossLib.srw_ss()) [boolTheory.IMP_DISJ_THM])
    end

  fun replay_alpha_equiv (source :: mappings) =
        CPC_ProofParser.alpha_equivalence source mappings
    | replay_alpha_equiv [] =
        raise ERR "alpha_equiv" "expected a quantified source term"

  (* If the branches of a Boolean conditional are complements, cvc5 rewrites
     the conditional to equality between its condition and then-branch.  The
     sole premise records that complement relation; propositional replay
     checks the precise general shape. *)
  (* (~y = x) ==> ((if c then x else y) = (c = x)) *)
  val ite_neg_branch_law =
    let
      val c = Term.mk_var ("c", Type.bool)
      val x = Term.mk_var ("x", Type.bool)
      val y = Term.mk_var ("y", Type.bool)
    in
      ([c, x, y], tautLib.TAUT_PROVE (boolSyntax.mk_imp
        (boolSyntax.mk_eq (boolSyntax.mk_neg y, x),
         boolSyntax.mk_eq (boolSyntax.mk_cond (c, x, y),
           boolSyntax.mk_eq (c, x)))))
    end

  (* The rule's own premise ~else = then, over the argument objects
     themselves, is an instance of the law.  A premise of another shape,
     or over copies of the arguments, may relate to them only through
     their structure: the tautology checker sees that. *)
  fun replay_ite_neg_branch (args : located_term list) prems =
    case args of
      [condition_arg, then_arg, else_arg] =>
        let
          val condition = #term condition_arg
          val then_term = #term then_arg
          val else_term = #term else_arg
          val premise = expect_one_premise "ite-neg-branch" prems
          val rule_premise =
            case Lib.total boolSyntax.dest_eq (Thm.concl premise) of
              SOME (negation, positive) =>
                Portable.pointer_eq (positive, then_term) andalso
                (case Lib.total boolSyntax.dest_neg negation of
                   SOME negated => Portable.pointer_eq (negated, else_term)
                 | NONE => false)
            | NONE => false
          val theorem =
            if rule_premise then
              Thm.MP (Library.law_specl ite_neg_branch_law
                [condition, then_term, else_term]) premise
            else
              let
                val target = boolSyntax.mk_eq
                  (boolSyntax.mk_cond (condition, then_term, else_term),
                   boolSyntax.mk_eq (condition, then_term))
              in
                tautological_consequence premise target
                handle Feedback.HOL_ERR _ =>
                  raise ERR "ite-neg-branch"
                    "premise does not establish complementary Boolean branches"
              end
          val c = #provenance condition_arg
          val x = #provenance then_arg
          val y = #provenance else_arg
        in
          exact_result
            (EqualityProvenance (ApplicationProvenance ("ite", [c, x, y]),
               EqualityProvenance (c, x))) theorem
        end
    | _ => raise ERR "ite-neg-branch"
        "expected condition, then-branch, and else-branch arguments"

  fun mk_disj_terms [tm] = tm
    | mk_disj_terms (tm :: rest) = boolSyntax.mk_disj (tm, mk_disj_terms rest)
    | mk_disj_terms [] = boolSyntax.F

  (* Operand selection of the eleven clausal-elimination rules
       ~(a ==> b)  NotImpliesElim1 / 2   a (current) / ~b (finished)
       a ==> b     ImpliesElim           ~a \/ b
       a = b       EquivElim1 / 2        ~a \/ b / a \/ ~b
       ~(a = b)    NotEquivElim1 / 2     a \/ b / ~a \/ ~b
       if c then a else b      IteElim1 / 2       ~c \/ a / c \/ b
       ~(if c then a else b)   NotIteElim1 / 2    ~c \/ ~a / c \/ ~b
     The descriptor's constructor is the reader of the premise: an
     implication or an equation with two operands, or a conditional with
     three.  Each carries [negated] (the premise is read below a negation)
     and a result whose operands are named for that reader, so a literal
     cannot name an operand its reader lacks.  The conditional rules keep a
     premise that has reduced to T (see [clausal_keeps_reduced_true]). *)
  structure ClausalPlan =
  struct
    structure P=CPC_Proof
    datatype clausal_rule = NotImpliesElim1 | NotImpliesElim2 | ImpliesElim
      | EquivElim1 | EquivElim2 | NotEquivElim1 | NotEquivElim2
      | IteElim1 | IteElim2 | NotIteElim1 | NotIteElim2
    fun clausal_handler rule =
      case rule of
        NotImpliesElim1 => P.HNotImpliesElim1
      | NotImpliesElim2 => P.HNotImpliesElim2
      | ImpliesElim => P.HImpliesElim
      | EquivElim1 => P.HEquivElim1
      | EquivElim2 => P.HEquivElim2
      | NotEquivElim1 => P.HNotEquivElim1
      | NotEquivElim2 => P.HNotEquivElim2
      | IteElim1 => P.HIteElim1
      | IteElim2 => P.HIteElim2
      | NotIteElim1 => P.HNotIteElim1
      | NotIteElim2 => P.HNotIteElim2
    datatype clausal_polarity = ClausalPositive | ClausalNegative
    datatype binary_operand = ClausalLeft | ClausalRight
    datatype ternary_operand = ClausalCondition | ClausalThen | ClausalElse
    type 'operand clausal_literal = 'operand * clausal_polarity
    datatype implication_result = ClausalCurrent of binary_operand
      | ClausalFinished of binary_operand
      | ClausalClause of binary_operand clausal_literal *
          binary_operand clausal_literal
    datatype clausal_descriptor =
        ClausalImplication of {negated:bool,result:implication_result}
      | ClausalEquivalence of {negated:bool,
          literals:binary_operand clausal_literal *
                   binary_operand clausal_literal}
      | ClausalConditional of {negated:bool,
          literals:ternary_operand clausal_literal *
                   ternary_operand clausal_literal}
    datatype 'item clausal_selection = SelectedCurrent of 'item
      | SelectedFinished of 'item
      | SelectedClause of 'item clausal_literal * 'item clausal_literal
    local
      val left_negative = (ClausalLeft,ClausalNegative)
      val left_positive = (ClausalLeft,ClausalPositive)
      val right_negative = (ClausalRight,ClausalNegative)
      val right_positive = (ClausalRight,ClausalPositive)
      val condition_negative = (ClausalCondition,ClausalNegative)
      val condition_positive = (ClausalCondition,ClausalPositive)
      val then_positive = (ClausalThen,ClausalPositive)
      val then_negative = (ClausalThen,ClausalNegative)
      val else_positive = (ClausalElse,ClausalPositive)
      val else_negative = (ClausalElse,ClausalNegative)
      fun implication negated result =
        ClausalImplication {negated=negated,result=result}
      fun equivalence negated literals =
        ClausalEquivalence {negated=negated,literals=literals}
      fun conditional negated literals =
        ClausalConditional {negated=negated,literals=literals}
    in
      fun clausal_descriptor rule =
        case rule of
          NotImpliesElim1 => implication true (ClausalCurrent ClausalLeft)
        | NotImpliesElim2 => implication true (ClausalFinished ClausalRight)
        | ImpliesElim => implication false
            (ClausalClause (left_negative,right_positive))
        | EquivElim1 => equivalence false (left_negative,right_positive)
        | EquivElim2 => equivalence false (left_positive,right_negative)
        | NotEquivElim1 => equivalence true (left_positive,right_positive)
        | NotEquivElim2 => equivalence true (left_negative,right_negative)
        | IteElim1 => conditional false (condition_negative,then_positive)
        | IteElim2 => conditional false (condition_positive,else_positive)
        | NotIteElim1 => conditional true (condition_negative,then_negative)
        | NotIteElim2 => conditional true (condition_positive,else_negative)
    end
    (* Whether a premise that has reduced to T is kept as it is (the
       conditional rules) rather than read for operands. *)
    fun clausal_keeps_reduced_true descriptor =
      case descriptor of
        ClausalImplication _ => false
      | ClausalEquivalence _ => false
      | ClausalConditional _ => true
    (* The one selection of a descriptor's literals.  Each reader reads its
       operands, below a negation when its argument says so; the descriptor
       picks the literals out of what its own reader returned. *)
    fun clausal_select descriptor {implication,equivalence,conditional} =
      let
        fun binary (left,_) ClausalLeft = left
          | binary (_,right) ClausalRight = right
        fun ternary (condition,_,_) ClausalCondition = condition
          | ternary (_,then_item,_) ClausalThen = then_item
          | ternary (_,_,else_item) ClausalElse = else_item
        fun pick lookup (operand,polarity) = (lookup operand,polarity)
      in
        case descriptor of
          ClausalImplication {negated,result} =>
            let val lookup = binary (implication negated)
            in case result of
                ClausalCurrent operand => SelectedCurrent (lookup operand)
              | ClausalFinished operand => SelectedFinished (lookup operand)
              | ClausalClause (first,second) =>
                  SelectedClause (pick lookup first,pick lookup second)
            end
        | ClausalEquivalence {negated,literals=(first,second)} =>
            let val lookup = binary (equivalence negated)
            in SelectedClause (pick lookup first,pick lookup second) end
        | ClausalConditional {negated,literals=(first,second)} =>
            let val lookup = ternary (conditional negated)
            in SelectedClause (pick lookup first,pick lookup second) end
      end
    fun clausal_literals descriptor {positive,negative} readers =
      let
        fun literal (item,ClausalPositive) = positive item
          | literal (item,ClausalNegative) = negative item
      in
        case clausal_select descriptor readers of
          SelectedCurrent item => [positive item]
        | SelectedFinished item => [negative item]
        | SelectedClause (first,second) =>
            let val first_literal = literal first
                val second_literal = literal second
            in [first_literal,second_literal] end
      end
  end

  (* The clause a clausal-elimination rule derives, from the descriptor
     ClausalPlan gives it: the descriptor's literals, as a
     disjunction, over operands read from the premise (below a negation
     when the descriptor says so). *)
  local
    structure Plan = ClausalPlan
  in
    fun clausal_occurrences rule (premise : located_term) =
      let
        val descriptor = Plan.clausal_descriptor rule
        val name = CPC_Proof.handler_name (Plan.clausal_handler rule)
        fun body false = premise
          | body true =
              let val term = boolSyntax.dest_neg (#term premise) in
                case #provenance premise of
                  ApplicationProvenance ("not", [operand]) =>
                    {term = term, provenance = operand}
                | _ => unavailable_occurrence
                    (name ^ " lacks negated operand provenance") term
              end
        (* Only a conditional row reports a premise of the wrong shape,
           with the premise; the other rows let the term-syntax error
           through. *)
        fun conditional negated =
          let
            val source = body negated
            val (c, t, e) = boolSyntax.dest_cond (#term source)
            val children = source_operands name source [c, t, e]
          in
            case children of [c, t, e] => (c, t, e)
            | _ => raise ERR name "expected three conditional operands"
          end
          handle Feedback.HOL_ERR _ =>
            raise ERR name ("premise is not a " ^
              (if negated then "negated " else "") ^
              "conditional: " ^ Library.term_to_string (#term premise))
      in
        Plan.clausal_literals descriptor
          {positive = Lib.I, negative = negate_occurrence}
          {implication = binary_occurrences name boolSyntax.dest_imp o body,
           equivalence = binary_occurrences name boolSyntax.dest_eq o body,
           conditional = conditional}
      end

    (* A premise canonical replay reduced to T is kept by the conditional
       rules, whose descriptors say so. *)
    fun replay_clausal_elimination rule premise_steps =
      let
        val name = CPC_Proof.handler_name (Plan.clausal_handler rule)
        val step = expect_one_premise name premise_steps
        val premise = step_theorem step
        val premise_term = Thm.concl premise
        val keeps_true =
          Plan.clausal_keeps_reduced_true (Plan.clausal_descriptor rule)
      in
        if keeps_true andalso Term.aconv premise_term boolSyntax.T
        then #result step
        else
          let
            val literals = clausal_occurrences rule (step_located step)
            val clause = mk_disj_terms (List.map #term literals)
            (* The clause was read from the arguments of the premise's
               connective, below its negation if it has one. *)
            val body = Option.getOpt
              (Lib.total boolSyntax.dest_neg premise_term, premise_term)
            val theorem = schematic_consequence
              (#2 (boolSyntax.strip_comb body)) premise clause
          in
            case (rule, literals) of
              (Plan.NotImpliesElim1,
               [{term, provenance = UnavailableProvenance reason}]) =>
                 exact_result (conjunction_free_semantic_provenance reason term)
                   theorem
            | _ => clause_occurrence_result name theorem literals
          end
      end

    fun replay_equiv_elim rule contradiction premise_steps =
      let
        val name = CPC_Proof.handler_name (Plan.clausal_handler rule)
        val step = expect_one_premise name premise_steps
        val premise = step_theorem step
        fun derived () =
          let
            val (left, right) = boolSyntax.dest_eq (Thm.concl premise)
            val literals = clausal_occurrences rule (step_located step)
            val target = mk_disj_terms (List.map #term literals)
            val denied = Thm.ASSUME (boolSyntax.mk_neg target)
            fun contradict clause = Thm.MP (Thm.NOT_ELIM denied) clause
          in
            clause_occurrence_result name
              (Thm.CCONTR target (contradiction premise left right contradict))
              literals
          end
      in
        derived ()
        handle error as Feedback.HOL_ERR _ =>
          if Term.aconv (Thm.concl premise) boolSyntax.T then #result step
          else raise error
      end
  end

  fun replay_not_implies_elim1 prems = replay_clausal_elimination
    ClausalPlan.NotImpliesElim1 prems

  fun replay_not_implies_elim2 prems = replay_clausal_elimination
    ClausalPlan.NotImpliesElim2 prems

  (* |- (t1 ==> t2) = ~t1 \/ t2, instantiated at the premise's operands *)
  local
    val law = Drule.SPEC_ALL boolTheory.IMP_DISJ_THM
    val (antecedent, consequent) =
      boolSyntax.dest_imp (boolSyntax.lhs (Thm.concl law))
  in
    fun replay_implies_elim premise_steps =
      let
        val step = expect_one_premise "implies_elim" premise_steps
        val (left, right) = binary_occurrences "implies_elim"
          boolSyntax.dest_imp (step_located step)
        val theorem = Thm.EQ_MP (Thm.INST
          [{redex = antecedent, residue = #term left},
           {redex = consequent, residue = #term right}] law) (step_theorem step)
      in
        clause_occurrence_result "implies_elim"
          theorem [negate_occurrence left, right]
      end
  end

  (* The premise's clause without the literals alpha-equivalent to an
     earlier one. *)
  fun replay_factoring (premise_steps : replayed_step list) =
    let
      val premise_step = case premise_steps of
          [premise_step] => premise_step
        | _ => raise ERR "factoring" "expected exactly one CPC premise"
      val premise = case #clause (#result premise_step) of
          SOME clause => clause
        | NONE =>
            let
              val theorem = step_theorem premise_step
              val term = Thm.concl theorem
              val literals =
                if boolSyntax.is_disj term then
                  connective_operands
                    {term = term,
                     provenance = step_provenance premise_step}
                else [term]
            in SmtClause.from_literals literals theorem end
      fun unique [] = []
        | unique ((literal : located_term) :: rest) = literal ::
            unique
              (List.filter (not o Term.aconv (#term literal) o #term) rest)
      val survivors = unique (resolution_occurrences
        (step_located premise_step) (SmtClause.literals premise))
      val result = valOf (SmtClause.align (List.map #term survivors) premise)
    in clause_occurrence_result "factoring" (SmtClause.theorem result)
      survivors end

  (* The laws are stated over p and q; replay instantiates both at once. *)
  val binary_clause_laws =
    (Term.mk_var ("p", Type.bool), Term.mk_var ("q", Type.bool),
     [("cnf_equiv_neg1", HolSmtTheory.cnf_equiv_neg1),
      ("cnf_equiv_neg2", HolSmtTheory.cnf_equiv_neg2),
      ("cnf_equiv_pos1", HolSmtTheory.cnf_equiv_pos1),
      ("cnf_equiv_pos2", HolSmtTheory.cnf_equiv_pos2),
      ("cnf_xor_neg1", HolSmtTheory.cnf_xor_neg1),
      ("cnf_xor_neg2", HolSmtTheory.cnf_xor_neg2),
      ("cnf_xor_pos1", HolSmtTheory.cnf_xor_pos1),
      ("cnf_xor_pos2", HolSmtTheory.cnf_xor_pos2)])

  (* The kernel comparison preserves physical DAG sharing and uses an
     operation-local identity memo.  Reuse it rather than retain a second
     alpha-equivalence engine and recount each candidate's entire DAG. *)
  val shared_aconv = Term.aconv

  val boolean_dag_bucket_count = 16381

  fun boolean_dag_string_hash string =
    let
      fun loop index hash =
        if index = String.size string then hash
        else loop (index + 1)
          ((hash * 33 + Char.ord (String.sub (string, index))) mod
           boolean_dag_bucket_count)
    in loop 0 5381 end

  fun boolean_dag_term_hash 0 term =
        if Term.is_var term then
          (boolean_dag_string_hash (#1 (Term.dest_var term)) + 11) mod
          boolean_dag_bucket_count
        else if Term.is_const term then
          (boolean_dag_string_hash (#Name (Term.dest_thy_const term)) + 17)
          mod boolean_dag_bucket_count
        else if Term.is_abs term then 23
        else 29
    | boolean_dag_term_hash depth term =
        if Term.is_comb term then
          (41 * boolean_dag_term_hash (depth - 1) (Term.rator term) +
           67 * boolean_dag_term_hash (depth - 1) (Term.rand term) + 31)
          mod boolean_dag_bucket_count
        else if Term.is_abs term then
          (73 * boolean_dag_term_hash (depth - 1) (Term.body term) + 37)
          mod boolean_dag_bucket_count
        else boolean_dag_term_hash 0 term

  (* Physical memo keys need no binder view. Keep the old routes for
     binder-free terms, leaving potentially shared abstraction bodies opaque. *)
  fun boolean_dag_opaque_hash 0 term = boolean_dag_term_hash 0 term
    | boolean_dag_opaque_hash depth term =
        if Term.is_comb term then
          (41 * boolean_dag_opaque_hash (depth-1) (Term.rator term) +
           67 * boolean_dag_opaque_hash (depth-1) (Term.rand term) + 31) mod
          boolean_dag_bucket_count
        else boolean_dag_term_hash 0 term

  (* Prove a shared Boolean circuit without expanding its unfolded tree.
     Every internal node receives a Tseitin variable; instantiation followed
     by reflexivity discharges the exact defining equations.  A [Budgeted]
     proof refuses past the direct SAT definition count and the bit-blast
     step time, so its caller's next procedure runs; an [Unbudgeted] one is
     a last attempt. *)
  fun prove_boolean_dag_tautology_within
      budget chunk_depth prover stops leaf_conversion label goal =
    let
      val bucket_count = boolean_dag_bucket_count
      val graph = SmtBooleanGraph.new
        {chunk_depth = chunk_depth, stops = stops,
         stop_conversion = leaf_conversion, leaf = fn term => term,
         unfold = fn _ => NONE}
      val root = #circuit graph goal
      val definitions = #definitions graph ()
      val substitutions = #substitutions graph ()
      val definition_term = boolSyntax.lhs (Thm.concl
        (SmtCircuitSat.balanced_equivalences
          (List.map (fn (_, definition, _) => Thm.REFL definition)
            definitions)))
      val template =
        if List.null definitions then root
        else boolSyntax.mk_imp (definition_term, root)
      val _ = budget = SmtResource.Unbudgeted orelse
        List.length definitions <= 1200 orelse
        raise ERR "circuit" "Boolean circuit exceeds the direct SAT limit"
      val law = SmtResource.with_step_budget budget "FloatingPoint" label
        prover template
      val theorem = observed_inst substitutions law
      val result =
        if List.null definitions then theorem
        else
          let
            val antecedent = #1 (boolSyntax.dest_imp (Thm.concl theorem))
            fun prove_definition ((term, _, proof), instantiated) =
              let
                val base =
                  case proof of
                    SOME theorem =>
                      SmtSkeletonProve.anchor_left term theorem
                  | NONE => Thm.REFL term
              in Thm.EQ_MP (Thm.REFL instantiated) base end
            val instantiated_definitions = boolSyntax.strip_conj antecedent
            val proofs = ListPair.mapEq prove_definition
              (definitions, instantiated_definitions)
            val conjunction = SmtCircuitSat.balanced_conjunction proofs
          in Thm.MP theorem (Thm.EQ_MP (Thm.REFL antecedent) conjunction) end
      val alignment_memo = Array.array
        (bucket_count, [] : (Term.term * Term.term * Thm.thm) list)
      fun alignment_index left right =
        (boolean_dag_term_hash 3 left * 67 +
         boolean_dag_term_hash 3 right) mod bucket_count
      fun alignment_peek left right =
        case List.find (fn (saved_left, saved_right, _) =>
            Portable.pointer_eq (saved_left, left) andalso
            Portable.pointer_eq (saved_right, right))
            (Array.sub (alignment_memo, alignment_index left right)) of
          SOME (_, _, theorem) => SOME theorem
        | NONE => NONE
      fun alignment_insert left right theorem =
        let val index = alignment_index left right in
          Array.update
            (alignment_memo, index,
             (left, right, theorem) :: Array.sub (alignment_memo, index))
        end
      fun align left right =
        case alignment_peek left right of
          SOME theorem => theorem
        | NONE =>
            let
              val theorem =
                if Portable.pointer_eq (left, right) then Thm.REFL left
                else if Term.is_comb left andalso Term.is_comb right then
                  Thm.MK_COMB
                    (align (Term.rator left) (Term.rator right),
                     align (Term.rand left) (Term.rand right))
                else if Term.aconv left right then
                  SmtSkeletonProve.anchor_right right (Thm.REFL left)
                else raise ERR "circuit"
                  "instantiated Boolean circuit endpoint differs"
              val _ = alignment_insert left right theorem
            in theorem end
      val exact = Thm.EQ_MP (align (Thm.concl result) goal) result
    in exact end

  fun prove_boolean_dag_tautology_with_leaf_conversion_using
      chunk_depth prover stops leaf_conversion label goal =
    prove_boolean_dag_tautology_within SmtResource.Budgeted
      chunk_depth prover stops leaf_conversion label goal

  fun prove_boolean_dag_tautology_compact label goal =
    prove_boolean_dag_tautology_with_leaf_conversion_using
      (SOME 3) (Library.contain_sat HolSatLib.SAT_PROVE) []
      (fn _ => NONE) label goal

  (* The dictionary of the theory operators, as the parsers hold it. *)
  val (theory_tydict, theory_base_tmdict) =
    SmtLib_Logics.parsedicts_of_logic "ALL"
  val theory_tmdict = Library.union_dict theory_base_tmdict
    SmtLib_Theories.CVC5_Seq.tmdict

  (* The dictionary that parses the terms of the proof that is replayed,
     built when a congruence first needs it.  Without a translation it
     holds the theory operators only. *)
  fun proof_dictionary dicts =
    let
      val built = ref NONE
    in
      fn () =>
        case !built of
          SOME dictionary => dictionary
        | NONE =>
            let
              val dictionary =
                CPC_ProofParser.proof_term_dictionaries (dicts ())
            in built := SOME dictionary; dictionary end
    end
  val theory_dictionary =
    proof_dictionary (fn () => (theory_tydict, theory_tmdict))
  val term_dictionary = ref theory_dictionary

  (* The parser's translation of an operator, with its parameters, applied
     to variables of the given types: it holds each variable where the
     translation puts that operand.  One template serves every congruence
     with the same operator and types. *)
  val compare_template_key = Lib.pair_compare
    (Lib.list_compare String.compare, Lib.list_compare Type.compare)
  fun new_operator_templates () =
    Redblackmap.mkDict compare_template_key :
      (string list * Type.hol_type list, Term.term list * Term.term)
      Redblackmap.dict
  val operator_templates = ref (new_operator_templates ())

  fun operator_template name parameters types =
    let val key = (name :: parameters, types) in
      case Redblackmap.peek (!operator_templates, key) of
        SOME template => template
      | NONE =>
          let
            val variables = List.map Term.genvar types
            val template = (variables, CPC_ProofParser.parse_application
              (!term_dictionary ()) name parameters variables)
          in
            operator_templates := Redblackmap.insert
              (!operator_templates, key, template);
            template
          end
    end

  (* [|- term = term'], where [term'] reduces the applications of lambdas
     at the head of [term], argument by argument.  The parsers apply the
     lambda of a declared function so. *)
  fun reduced_application term =
    case Lib.total Term.dest_comb term of
      NONE => Thm.REFL term
    | SOME (function, operand) =>
        let
          val head = Thm.AP_THM (reduced_application function) operand
          val applied = boolSyntax.rhs (Thm.concl head)
        in
          if Term.is_abs (Term.rator applied) then
            Thm.TRANS head (beta_boundary applied)
          else head
        end

  (* CPC's HO_CONG omits both :args and its conclusion.  For an n-ary
     application cvc5 emits the function equality followed by one equality
     per argument, which is a left-to-right fold of the kernel's MK_COMB
     rule over the curried application.  Each side is the application that
     the parser makes of that side of the premises. *)
  fun replay_ho_cong prems =
    case prems of
      function_equality :: (argument_equalities as _ :: _) =>
        let
          val theorem =
            List.foldl
              (fn (argument_equality, applied) =>
                 Thm.MK_COMB (applied, argument_equality))
              function_equality argument_equalities
            handle Feedback.HOL_ERR holerr =>
              raise ERR "ho_cong"
                ("MK_COMB rejected CPC premise types: " ^
                 Feedback.message_of holerr)
          val (left_function, right_function) =
            boolSyntax.dest_eq (Thm.concl function_equality)
          val (left_operands, right_operands) =
            ListPair.unzip
              (List.map (boolSyntax.dest_eq o Thm.concl) argument_equalities)
          fun parsed function operands application =
            if Term.is_abs function andalso
               not (Term.aconv application
                      (SmtLib_Parser.apply_term
                         (#2 (!term_dictionary ())) "@" []
                         (function :: operands)))
            then reduced_application application
            else Thm.REFL application
          val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
        in
          Thm.TRANS
            (Thm.SYM (parsed left_function left_operands left))
            (Thm.TRANS theorem (parsed right_function right_operands right))
        end
    | _ => raise ERR "ho_cong"
        "expected a function equality and at least one argument equality"

  (* [|- part = part'], where [part] is an instance of [pattern] that holds
     the left side of a premise wherever [pattern] holds its variable, and
     [part'] holds the right side there.  NONE if [pattern] holds none.
     Where [part] is what a parser makes of a premise side, [part'] is what
     it makes of the other. *)
  fun rewrite_along variables prems pattern part =
    let
      fun mismatch () = raise ERR "cong"
        "premises do not rewrite the operands of the source"
      val assignments = ListPair.foldlEq (fn (variable, premise, map) =>
        Redblackmap.insert (map, variable, premise))
        (Redblackmap.mkDict Term.var_compare) (variables, prems)
      fun assigned term =
        if Term.is_var term then Redblackmap.peek (assignments, term)
        else NONE
      fun walk pattern part =
        if Portable.pointer_eq (pattern, part) then NONE
        else if Term.is_comb pattern then
          let
            val (operator_pattern, operand_pattern) = Term.dest_comb pattern
            val (operator, operand) = Term.dest_comb part
          in
            case (walk operator_pattern operator,
                  walk operand_pattern operand) of
              (NONE, NONE) => NONE
            | (operator_step, operand_step) => SOME (Thm.MK_COMB
                (Option.getOpt (operator_step, Thm.REFL operator),
                 Option.getOpt (operand_step, Thm.REFL operand)))
          end
        else if Term.is_abs pattern then
          let val (variable, body) = Term.dest_abs part in
            Option.map (Thm.ABS variable)
              (walk (boolSyntax.rhs (Thm.concl (Thm.BETA_CONV
                 (Term.mk_comb (pattern, variable))))) body)
          end
        else
          case assigned pattern of
            SOME premise =>
              let val left = boolSyntax.lhs (Thm.concl premise) in
                if Portable.pointer_eq (part, left) then SOME premise
                else if Term.aconv part left then
                  SOME (SmtSkeletonProve.anchor_left part premise)
                else mismatch ()
              end
          | NONE => if Term.aconv pattern part then NONE else mismatch ()
    in walk pattern part end

  (* cvc5's [cong] and [nary_cong]: premise i rewrites operand i of the
     source.  Where the translation of the source puts that operand follows
     from the source's metadata: its operand count for a conjunction or
     disjunction, the parser's translation of the operator, and otherwise
     the arguments of the HOL term. *)
  fun replay_positional_cong (source : located_term)
      (premise_steps : replayed_step list) =
    let
      val {term, provenance} = source
      val prems = List.map step_theorem premise_steps
      val endpoints =
        List.map (boolSyntax.dest_eq o Thm.concl) prems
      val arity = List.length prems
      val rights = List.map (fn step =>
        case step_provenance step of
          EqualityProvenance (_, right) => right
        | _ => UnavailableProvenance
            "congruence premise lacks equality provenance") premise_steps
      fun finish theorem right =
        let
          val theorem = retain_application_endpoints
            (SmtSkeletonProve.anchor_left term theorem)
        in
          if needs_provenance (Thm.concl theorem) then
            exact_result (EqualityProvenance (provenance, right)) theorem
          else raw_unavailable_result "congruence checked by position" theorem
        end
      (* The premises rewrite the operands that [template] places: [build]
         gives it for variables that stand for the premises' left sides. *)
      fun along (variables, template) prems =
        case rewrite_along variables prems template term of
          SOME theorem => theorem
        | NONE => raise ERR "cong" "the source does not hold the operands"
      fun operand_types prems =
        List.map (Term.type_of o boolSyntax.lhs o Thm.concl) prems
      fun unchanged prems = List.all is_reflexive_equality prems
      fun built build prems =
        if unchanged prems then Thm.REFL term
        else
          let val variables = List.map Term.genvar (operand_types prems)
          in along (variables, build variables) prems end
      (* The operands are the last arguments of the HOL application. *)
      fun last_arguments prems =
        built (fn variables =>
          let val (head, operands) = boolSyntax.strip_comb term in
            Term.list_mk_comb (head, List.take
              (operands, List.length operands - List.length variables) @
              variables)
          end) prems
      (* HO-Core application.  A function that no premise rewrites may be
         the lambda of a declared function, which the term holds applied. *)
      fun applied_function prems =
        case prems of
          first :: rest =>
            if is_reflexive_equality first then
              let
                val function = boolSyntax.lhs (Thm.concl first)
                val variables = List.map Term.genvar (operand_types rest)
                val application = Term.list_mk_comb (function, variables)
              in
                along (variables, boolSyntax.rhs
                  (Thm.concl (reduced_application application))) rest
              end
            else
              built (fn variables => Term.list_mk_comb
                (List.hd variables, List.tl variables)) prems
        | [] => raise ERR "cong" "expected premises"
      fun application name parameters prems =
        if unchanged prems then Thm.REFL term
        else if name = "<computed-head>" then last_arguments prems
        else if name = "@" orelse name = "_" then applied_function prems
        else if not (List.null parameters) orelse
                Option.isSome
                  (Redblackmap.peek (#2 (!term_dictionary ()), name))
        then along
          (operator_template name parameters (operand_types prems)) prems
        else last_arguments prems
      (* The parameters of an operator, which no premise rewrites, and the
         operands. *)
      fun split_parameters (ParameterProvenance name :: rest) =
            Lib.apfst (fn names => name :: names) (split_parameters rest)
        | split_parameters operands = ([], operands)
      (* An indexed operator may cite a reflexive premise for each index.
         Those premises assert the fixed parameters, not HOL operands. *)
      fun operand_premises parameters operands =
        let val count = List.length parameters in
          if count > 0 andalso arity = count + List.length operands then
            let
              fun check (parameter, (left, right)) =
                let val value =
                  CPC_ProofParser.parse_parameter (!term_dictionary ())
                    parameter
                in
                  if Term.aconv left value andalso Term.aconv right value
                  then ()
                  else raise ERR "cong"
                    "index premise differs from the fixed parameter"
                end
              val _ = ListPair.appEq check
                (parameters, List.take (endpoints, count))
            in (List.drop (prems, count), List.drop (rights, count)) end
          else (prems, rights)
        end
      (* A quantifier or abstraction has one premise, for the body below
         its whole binder block. *)
      fun under_binders () =
        let
          val (premise, (body, _), right) =
            case (prems, endpoints, rights) of
              ([premise], [endpoint], [right]) => (premise, endpoint, right)
            | _ => raise ERR "cong" "binder congruence expects one premise"
          fun lift surrounding current =
            let
              val {variables, body = rest, ...} =
                CPC_ProofParser.binder_view current
              fun matches () =
                if Term.aconv rest body then Thm.ALPHA rest body
                else CPC_ProofParser.align_cpc_binders rest body
              val (theorem, size) =
                case Lib.total matches () of
                  SOME bridge => (Thm.TRANS bridge premise, 0)
                | NONE => lift (variables @ surrounding) rest
            in
              (CPC_ProofParser.bind_equality surrounding current theorem,
               size + List.length variables)
            end
          val (theorem, size) = lift [] term
        in
          finish theorem
            (case provenance of
               BinderBlockProvenance (head, _, _) =>
                 BinderBlockProvenance (head, size, right)
             | BinderProvenance (head, _) => BinderProvenance (head, right)
             | _ => UnavailableProvenance
                 "congruence source lacks binder syntax")
        end
      fun connective list_mk record =
        finish (built list_mk prems) record
    in
      case provenance of
        ConjunctionProvenance _ =>
          connective boolSyntax.list_mk_conj
            (ConjunctionProvenance (CongruenceConjunction, rights))
      | ApplicationProvenance ("or", _) =>
          connective boolSyntax.list_mk_disj
            (ApplicationProvenance ("or", rights))
      | ApplicationProvenance (name, children) =>
          let
            val (parameters, operands) = split_parameters children
            val (prems, rights) = operand_premises parameters operands
          in
            finish (application name parameters prems)
              (if List.length operands = List.length prems then
                 ApplicationProvenance (name,
                   List.map ParameterProvenance parameters @ rights)
               else UnavailableProvenance
                 "congruence source syntax differs in arity")
          end
      | EqualityProvenance _ =>
          finish (last_arguments prems)
            (case rights of
               [left, right] => EqualityProvenance (left, right)
             | _ => UnavailableProvenance
                 "congruence source syntax differs in arity")
      | BinderBlockProvenance _ => under_binders ()
      | BinderProvenance _ => under_binders ()
      | _ =>
          if Term.is_abs term orelse boolSyntax.is_forall term orelse
             boolSyntax.is_exists term then under_binders ()
          else
            finish (last_arguments prems) (UnavailableProvenance
              "congruence source lacks application syntax")
    end

  fun replay_shared_trans_result premise_steps =
    let
      fun shared_phase name work =
        if cpc_trace_full () then
          let
            val timer = Timer.startCPUTimer ()
            val _ = Feedback.HOL_MESG ("CPC shared begin " ^ name)
            val _ = TextIO.flushOut TextIO.stdOut
            val result = profile ("CPC(trans:shared/" ^ name ^ ")")
              work ()
              handle exn =>
                let
                  val {nongc, ...} = Timer.checkCPUTimes timer
                  val _ = Feedback.HOL_MESG
                    ("CPC shared failed " ^ name ^ " cpu=" ^
                     Time.toString (#usr nongc))
                  val _ = TextIO.flushOut TextIO.stdOut
                in raise exn end
            val {nongc, ...} = Timer.checkCPUTimes timer
            val _ = Feedback.HOL_MESG
              ("CPC shared end " ^ name ^ " cpu=" ^
               Time.toString (#usr nongc))
            val _ = TextIO.flushOut TextIO.stdOut
          in result end
        else work ()
      fun same left right =
        shared_phase "compare" (fn () => shared_aconv left right)
      fun compose (next_step, (accumulated, accumulated_provenance)) =
        let
          val next = step_theorem next_step
          val (_, accumulated_right) =
            boolSyntax.dest_eq (Thm.concl accumulated)
          val (next_left, _) = boolSyntax.dest_eq (Thm.concl next)
          val theorem =
            if Portable.pointer_eq (accumulated_right, next_left) then
              Thm.TRANS accumulated next
            else if same accumulated_right next_left then
              (* equal but not shared: state the equality of the middle
                 terms node by node, which the kernel checks quickly *)
              Thm.TRANS (Thm.TRANS accumulated
                (shared_phase "nodewise" (fn () =>
                   SmtSkeletonProve.nodewise_equality accumulated_right
                     next_left))) next
            else raise ERR "trans"
              ("CPC equality premises do not compose; first=" ^
               Library.thm_to_string accumulated ^ "; next=" ^
               Library.thm_to_string next)
          val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
          fun exact_if_conjunction_free term provenance =
            case provenance of
              UnavailableProvenance reason =>
                conjunction_free_semantic_provenance reason term
            | AmbiguousProvenance reason =>
                conjunction_free_semantic_provenance reason term
            | exact => exact
        in
          (theorem, EqualityProvenance
            (exact_if_conjunction_free left
               (equality_endpoint 0 accumulated_provenance),
             exact_if_conjunction_free right
               (equality_endpoint 1 (step_provenance next_step))))
        end
      val (theorem, provenance) =
        case premise_steps of
          [] => raise ERR "trans" "expected CPC equality premises"
        | first :: rest =>
            let val theorem = step_theorem first in
              if boolSyntax.is_eq (Thm.concl theorem) then
                List.foldl compose (theorem, step_provenance first) rest
              else raise ERR "trans"
                "expected an equality as the first premise"
            end
    in
      exact_result provenance theorem
    end

  fun replay_reordering prems args =
    let
      val premise = expect_one_premise "reordering" prems
      val target = expect_one_arg "reordering" args
      fun same left right = shared_aconv left right
      fun contains target literal =
        same target literal orelse
        (case Lib.total boolSyntax.dest_disj target of
           SOME (left, right) =>
             contains left literal orelse contains right literal
         | NONE => false)
      fun introduce theorem into =
        if same (Thm.concl theorem) into then theorem
        else
          let val (left, right) = boolSyntax.dest_disj into in
            if contains left (Thm.concl theorem) then
              Thm.DISJ1 (introduce theorem left) right
            else
              Thm.DISJ2 left (introduce theorem right)
          end
      fun derive theorem =
        if contains target (Thm.concl theorem) then
          introduce theorem target
        else
          let
            val (left, right) = boolSyntax.dest_disj (Thm.concl theorem)
              handle Feedback.HOL_ERR _ => raise ERR "reordering"
                "source literal is absent from target clause"
          in
            Thm.DISJ_CASES theorem
              (derive (Thm.ASSUME left))
              (derive (Thm.ASSUME right))
          end
    in
      derive premise
      handle Feedback.HOL_ERR _ =>
        derive (Rewrite.PURE_REWRITE_RULE
          [Thm.CONJUNCT1 boolTheory.NOT_CLAUSES] premise)
    end

  fun replay_normalized_reordering canon prems target =
    let
      val normalized_prems = List.map (Conv.CONV_RULE canon) prems
      val target_norm = canon target
      val normalized_target = boolSyntax.rhs (Thm.concl target_norm)
      val theorem =
        if Term.aconv normalized_target boolSyntax.T then
          retain_all boolTheory.TRUTH normalized_prems
        else replay_reordering normalized_prems [normalized_target]
    in
      Thm.EQ_MP (Thm.SYM target_norm) theorem
    end

  val expand_real_div_conv = Conv.QCONV
    (Conv.TOP_DEPTH_CONV SmtReplayCanon.real_div_conv)

  fun real_div_reordering_conv strong_canon = compose_normal_form_conv
    expand_real_div_conv strong_canon

  fun clause_from_implication implication =
    let
      val (premise, consequent) =
        boolSyntax.dest_imp (Thm.concl implication)
      val negated = boolSyntax.mk_neg premise
      val positive_case = Thm.DISJ1
        (Thm.MP implication (Thm.ASSUME premise)) negated
      val negative_case = Thm.DISJ2 consequent
        (Thm.ASSUME negated)
    in
      Thm.DISJ_CASES
        (Thm.SPEC premise boolTheory.EXCLUDED_MIDDLE)
        positive_case negative_case
    end

  (* The disjunction [disjunction], with operands [operands], from the
     operand [selected]. *)
  fun disjunction_from_operand operands selected =
    SmtClause.theorem (valOf (SmtClause.align operands
      (SmtClause.from_literals [selected] (Thm.ASSUME selected))))

  (* cnf_and_pos proves (~F \/ Fi) and cnf_or_neg (F \/ ~Fi). *)
  fun replay_indexed_cnf name is_conjunction args =
    let
      val connective = if is_conjunction then "conjunction" else "disjunction"
      val (aggregate, index) = case args of
          [aggregate, index_tm : located_term] =>
            (aggregate, operand_index name
              (numSyntax.dest_numeral
                (intSyntax.dest_injected (#term index_tm))))
        | _ => raise ERR name ("expected " ^ connective ^ " and index")
      val operands = connective_operands aggregate
      val selected = List.nth (source_operands name aggregate operands, index)
        handle Subscript => raise ERR name
          ("CPC " ^ name ^ " index is outside the " ^ connective)
      val aggregate_term = #term aggregate
      val selected_term = #term selected
    in
      if is_conjunction then
        (Conv.CONV_RULE (Conv.REWR_CONV boolTheory.IMP_DISJ_THM)
           (Thm.DISCH aggregate_term
              (Library.conj_elim (Thm.ASSUME aggregate_term, selected_term))),
         [negate_occurrence aggregate, selected])
      else
        (clause_from_implication
           (Thm.DISCH selected_term
              (disjunction_from_operand operands selected_term)),
         [aggregate, negate_occurrence selected])
    end

  fun replay_cnf_with_literals "cnf_and_pos" args =
        replay_indexed_cnf "cnf_and_pos" true args
    | replay_cnf_with_literals "cnf_or_neg" args =
        replay_indexed_cnf "cnf_or_neg" false args
    | replay_cnf_with_literals name (located_args : located_term list) =
    let
      val args = List.map #term located_args
      fun binary dest = binary_occurrences name dest
      val implication = binary boolSyntax.dest_imp
      val equality = binary boolSyntax.dest_eq
      val neg = negate_occurrence
      fun xor tm =
        case boolSyntax.strip_comb tm of
          (head, [left, right]) =>
            if Term.same_const head
                (Term.prim_mk_const {Thy = "HolSmt", Name = "xor"})
            then (left, right)
            else raise ERR name "expected XOR"
        | _ => raise ERR name "expected binary XOR"
      fun ite (source : located_term) =
        let val (condition, then_term, else_term) =
          boolSyntax.dest_cond (#term source)
        in
          case source_operands name source [condition, then_term, else_term] of
            [condition, then_term, else_term] =>
              (condition, then_term, else_term)
          | _ => raise ERR name "expected three conditional operands"
        end
      fun connective source =
        source_operands name source (connective_operands source)
      val literals =
        case (name, located_args) of
          ("cnf_implies_neg1", [imp]) =>
            let val (left, _) = implication imp in [imp, left] end
        | ("cnf_implies_neg2", [imp]) =>
            let val (_, right) = implication imp in [imp, neg right] end
        | ("cnf_implies_pos", [imp]) =>
            let val (left, right) = implication imp
            in [neg imp, neg left, right] end
        | ("cnf_and_neg", [conjunction]) =>
            conjunction :: List.map neg (connective conjunction)
        | ("cnf_or_pos", [disjunction]) =>
            neg disjunction :: connective disjunction
        | ("cnf_equiv_neg1", [eq]) =>
            let val (left, right) = equality eq
            in [eq, left, right] end
        | ("cnf_equiv_neg2", [eq]) =>
            let val (left, right) = equality eq
            in [eq, neg left, neg right] end
        | ("cnf_equiv_pos1", [eq]) =>
            let val (left, right) = equality eq
            in [neg eq, neg left, right] end
        | ("cnf_equiv_pos2", [eq]) =>
            let val (left, right) = equality eq
            in [neg eq, left, neg right] end
        | ("cnf_xor_pos1", [x]) =>
            let val (left, right) = binary xor x
            in [neg x, left, right] end
        | ("cnf_xor_pos2", [x]) =>
            let val (left, right) = binary xor x
            in [neg x, neg left, neg right] end
        | ("cnf_xor_neg1", [x]) =>
            let val (left, right) = binary xor x
            in [x, neg left, right] end
        | ("cnf_xor_neg2", [x]) =>
            let val (left, right) = binary xor x
            in [x, left, neg right] end
        | ("cnf_ite_pos1", [if_term]) =>
            let val (condition, then_term, _) = ite if_term
            in [neg if_term, neg condition, then_term] end
        | ("cnf_ite_pos2", [if_term]) =>
            let val (condition, _, else_term) = ite if_term
            in [neg if_term, condition, else_term] end
        | ("cnf_ite_pos3", [if_term]) =>
            let val (_, then_term, else_term) = ite if_term
            in [neg if_term, then_term, else_term] end
        | ("cnf_ite_neg1", [if_term]) =>
            let val (condition, then_term, _) = ite if_term
            in [if_term, neg condition, neg then_term] end
        | ("cnf_ite_neg2", [if_term]) =>
            let val (condition, _, else_term) = ite if_term
            in [if_term, condition, neg else_term] end
        | ("cnf_ite_neg3", [if_term]) =>
            let val (_, then_term, else_term) = ite if_term
            in [if_term, neg then_term, neg else_term] end
        | _ => raise ERR name "unsupported CPC CNF rule argument shape"
      fun binary_clause dest =
        let
          val (left, right) = dest (List.hd args)
          val (p, q, laws) = binary_clause_laws
          val law = case List.find (fn (rule, _) => rule = name) laws of
              SOME (_, law) => law
            | NONE => raise ERR name "unknown binary CNF rule"
        in
          (* SmtClause already retains and checks the literal occurrences. *)
          Thm.INST
            [{redex = p, residue = left}, {redex = q, residue = right}] law
        end
      (* cnf_and_neg and cnf_or_pos, over one variable per operand: the
         aggregate literal stays intact and its complement is spread. *)
      fun schematic_nary_clause mk_connective negated =
        let
          val operands = connective_operands (List.hd located_args)
          val variables =
            List.map (fn _ => Term.genvar Type.bool) operands
          val aggregate = mk_connective variables
          val first = if negated then aggregate
            else boolSyntax.mk_neg aggregate
          val law = Conv.CONV_RULE
            (Conv.RAND_CONV (Rewrite.PURE_REWRITE_CONV
              [boolTheory.DE_MORGAN_THM, boolTheory.NOT_CLAUSES,
               Conv.GSYM boolTheory.DISJ_ASSOC]))
            (Thm.SPEC first boolTheory.EXCLUDED_MIDDLE)
        in
          observed_inst (ListPair.map (fn (variable, operand) =>
            {redex = variable, residue = operand}) (variables, operands)) law
        end
      val theorem =
      if name = "cnf_and_neg" then
        schematic_nary_clause boolSyntax.list_mk_conj true
      else if name = "cnf_or_pos" then
        schematic_nary_clause boolSyntax.list_mk_disj false
      else if String.isPrefix "cnf_equiv_" name then
        binary_clause boolSyntax.dest_eq
      else if String.isPrefix "cnf_xor_" name then
        binary_clause xor
      else
        let
          (* cnf_ite_* and cnf_implies_*: the clause is built from the
             arguments of the operator of the rule's one argument. *)
          val operands = #2 (boolSyntax.strip_comb (List.hd args))
          fun prove_ite clause = Tactical.TAC_PROOF (([], clause),
            Tactical.THEN (Tactic.COND_CASES_TAC, tautLib.TAUT_TAC))
        in
          schematic (if String.isPrefix "cnf_ite_" name then prove_ite
            else tautology name) operands
              (mk_disj_terms (List.map #term literals))
        end
    in (theorem, literals) end

  fun replay_not_equiv_elim1 prems = replay_clausal_elimination
    ClausalPlan.NotEquivElim1 prems

  fun replay_not_equiv_elim2 prems = replay_clausal_elimination
    ClausalPlan.NotEquivElim2 prems

  (* The kernel derivations of the two equivalence rules, from the
     premise [left = right] and the contradiction [contradict] of the
     denied target clause. *)
  fun equiv_elim1_contradiction premise left right contradict =
    let
      val left_proof = Thm.CCONTR left
        (contradict (Thm.DISJ1
          (Thm.ASSUME (boolSyntax.mk_neg left)) right))
      val not_right = Thm.NOT_INTRO (Thm.DISCH right
        (contradict (Thm.DISJ2
          (boolSyntax.mk_neg left) (Thm.ASSUME right))))
      val right_proof = Thm.EQ_MP premise left_proof
    in Thm.MP (Thm.NOT_ELIM not_right) right_proof end

  fun equiv_elim2_contradiction premise left right contradict =
    let
      val not_left = Thm.NOT_INTRO (Thm.DISCH left
        (contradict (Thm.DISJ1 (Thm.ASSUME left)
          (boolSyntax.mk_neg right))))
      val right_proof = Thm.CCONTR right
        (contradict (Thm.DISJ2 left
          (Thm.ASSUME (boolSyntax.mk_neg right))))
      val left_proof = Thm.EQ_MP (Thm.SYM premise) right_proof
    in Thm.MP (Thm.NOT_ELIM not_left) left_proof end

  fun replay_equiv_elim2 prems =
    replay_equiv_elim ClausalPlan.EquivElim2
      equiv_elim2_contradiction prems

  fun replay_equiv_elim1 prems =
    replay_equiv_elim ClausalPlan.EquivElim1
      equiv_elim1_contradiction prems

  fun arith_prove target =
    profile "CPC(rung:arith/cases)" SmtArithProve.prove_with_cases target
    handle Feedback.HOL_ERR _ =>
      profile "CPC(rung:arith/full_simp)" Tactical.TAC_PROOF
        (([], target), bossLib.FULL_SIMP_TAC bossLib.arith_ss [])
    handle Feedback.HOL_ERR _ =>
      profile "CPC(rung:arith/int_arith)" Tactical.TAC_PROOF
        (([], target), intLib.ARITH_TAC)
    handle error as Feedback.HOL_ERR _ =>
      (* The rungs above treat totalized div/mod as opaque atoms, but
         cvc5 steps can rely on their definitions, e.g. that
         smt_emod_total a 0 = a. *)
      let
        val unfolding = Rewrite.PURE_REWRITE_CONV
          [HolSmtTheory.smt_ediv_total_def,
           HolSmtTheory.smt_emod_total_def] target
          handle Conv.UNCHANGED => raise error
        val unfolded = boolSyntax.rhs (Thm.concl unfolding)
      in
        Thm.EQ_MP (Thm.SYM unfolding)
          (profile "CPC(rung:arith/total_div_mod)" Tactical.TAC_PROOF
            (([], unfolded), intLib.ARITH_TAC))
      end

  val arith_prove_from_prems = prove_from_prems arith_prove

  fun replay_arith_abs_eq args =
    case args of
      [left, right] =>
        if Lib.equal (Term.type_of left) intSyntax.int_ty then
          let
            val target = boolSyntax.mk_eq
              (boolSyntax.mk_eq
                (intSyntax.mk_absval left, intSyntax.mk_absval right),
               boolSyntax.mk_disj
                 (boolSyntax.mk_eq (left, right),
                  boolSyntax.mk_eq (left, intSyntax.mk_negated right)))
            val instantiation =
              Term.match_term
                (Thm.concl integerTheory.INT_ABS_EQ_ABS) target
          in
            Drule.INST_TY_TERM instantiation integerTheory.INT_ABS_EQ_ABS
          end
        else
          let
            val target = boolSyntax.mk_eq
              (boolSyntax.mk_eq
                (realSyntax.mk_absval left, realSyntax.mk_absval right),
               boolSyntax.mk_disj
                 (boolSyntax.mk_eq (left, right),
                  boolSyntax.mk_eq (left, realSyntax.mk_negated right)))
            fun closed side =
              not (Library.exists_shared_subterm Term.is_var side)
          in
            (* Equal sides, or a closed one, go whole: the prover evaluates
               them faster than it decides the law over variables *)
            if Term.aconv left right orelse closed left orelse closed right
            then arith_prove target
            else schematic arith_prove [left, right] target
          end
    | _ => raise ERR "arith-abs-eq" "expected two arithmetic arguments"

  fun replay_arith_abs_int_gt args =
    case args of
      [_, _] => Library.law_specl abs_gt_law args
    | _ => raise ERR "arith-abs-int-gt"
        "expected two integer arguments"

  (* cvc5 uses the same CPC arithmetic rules over Int and Real.  The HOL
     constructors are type-specific, so select the integer form first and
     fall back to the real form while retaining the certificate's shape. *)
  fun arith_less (left, right) =
    intSyntax.mk_less (left, right)
    handle Feedback.HOL_ERR _ => realSyntax.mk_less (left, right)

  fun arith_leq (left, right) =
    intSyntax.mk_leq (left, right)
    handle Feedback.HOL_ERR _ => realSyntax.mk_leq (left, right)

  fun arith_greater (left, right) =
    intSyntax.mk_greater (left, right)
    handle Feedback.HOL_ERR _ => realSyntax.mk_greater (left, right)

  fun arith_geq (left, right) =
    intSyntax.mk_geq (left, right)
    handle Feedback.HOL_ERR _ => realSyntax.mk_geq (left, right)

  fun arith_mult (left, right) =
    intSyntax.mk_mult (left, right)
    handle Feedback.HOL_ERR _ => realSyntax.mk_mult (left, right)

  fun arith_dest_greater tm =
    intSyntax.dest_greater tm
    handle Feedback.HOL_ERR _ => realSyntax.dest_greater tm

  fun arith_dest_less tm =
    intSyntax.dest_less tm
    handle Feedback.HOL_ERR _ => realSyntax.dest_less tm

  fun arith_dest_leq tm =
    intSyntax.dest_leq tm
    handle Feedback.HOL_ERR _ => realSyntax.dest_leq tm

  fun arith_dest_geq tm =
    intSyntax.dest_geq tm
    handle Feedback.HOL_ERR _ => realSyntax.dest_geq tm

  fun replay_arith_mult_abs_comparison prems =
    let
      datatype direct_factor_relation =
          DirectAbsEq of
            {theorem : Thm.thm, left : Term.term, right : Term.term}
        | DirectAbsGt of
            {theorem : Thm.thm, left : Term.term, right : Term.term}
      datatype strict_factor_relation =
          StrictAbsGt of
            {theorem : Thm.thm, left : Term.term, right : Term.term}
        | StrictAbsEqNonzero of
            {equality : Thm.thm, nonzero : Thm.thm,
             left : Term.term, right : Term.term}
      fun dest_abs term = intSyntax.dest_absval term
        handle Feedback.HOL_ERR _ => realSyntax.dest_absval term
      fun absval term = intSyntax.mk_absval term
        handle Feedback.HOL_ERR _ => realSyntax.mk_absval term
      fun zero term =
        if Lib.equal (Term.type_of term) intSyntax.int_ty then
          intSyntax.zero_tm
        else if Lib.equal (Term.type_of term) realSyntax.real_ty then
          realSyntax.zero_tm
        else raise ERR "arith_mult_abs_comparison"
          "expected integer or real absolute-value factors"
      fun dest_abs_equality theorem =
        let
          val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
        in (dest_abs left, dest_abs right) end
        handle Feedback.HOL_ERR _ =>
          raise ERR "arith_mult_abs_comparison"
            "expected an absolute-value equality"
      fun dest_abs_greater theorem =
        let
          val (left, right) = arith_dest_greater (Thm.concl theorem)
        in (dest_abs left, dest_abs right) end
        handle Feedback.HOL_ERR _ =>
          raise ERR "arith_mult_abs_comparison"
            "expected a strict absolute-value comparison"
      fun apply_context body theorem =
        let
          val variable = Term.genvar
            (Term.type_of (#1 (boolSyntax.dest_eq (Thm.concl theorem))))
          val context = Term.mk_abs (variable, body variable)
        in Conv.BETA_RULE (Thm.AP_TERM context theorem) end
      fun transport label equivalence theorem =
        let
          val (left, right) = boolSyntax.dest_eq (Thm.concl equivalence)
          val source = Thm.concl theorem
        in
          if Term.aconv source left then Thm.EQ_MP equivalence theorem
          else if Term.aconv source right then
            Thm.EQ_MP (Thm.SYM equivalence) theorem
          else raise ERR "arith_mult_abs_comparison"
            (label ^ " equivalence does not match the pairwise result")
        end
      fun require_same_type (left, right) =
        Lib.equal (Term.type_of left) (Term.type_of right) orelse
        raise ERR "arith_mult_abs_comparison"
          "all absolute-value factors must have the same arithmetic type"
      fun abs_mult_theorem (left, right) =
        if Lib.equal (Term.type_of left) intSyntax.int_ty then
          Drule.SPECL [left, right] integerTheory.INT_ABS_MUL
        else
          Drule.SPECL [left, right] realTheory.ABS_MUL
      fun abs_nonnegative term =
        if Lib.equal (Term.type_of term) intSyntax.int_ty then
          Drule.SPECL [term] integerTheory.INT_ABS_POS
        else
          Drule.SPECL [term] realTheory.ABS_POS
      fun greater_definition (left, right) =
        let
          val theorem =
            if Lib.equal (Term.type_of left) intSyntax.int_ty then
              integerTheory.INT_GT
            else realTheory.real_gt
        in
          Drule.SPECL [left, right] theorem
        end
      fun greater_as_less (left, right) theorem =
        transport "greater-to-less"
          (greater_definition (absval left, absval right)) theorem
      fun less_as_greater (left, right) theorem =
        transport "less-to-greater"
          (greater_definition (left, right)) theorem
      fun wrap_strict_products
          (left, right, factor, matching_factor, inner_relation) =
        let
          val left_bridge = abs_mult_theorem (left, factor)
          val right_bridge = abs_mult_theorem (right, matching_factor)
          val inner_right =
            arith_mult (absval right, absval matching_factor)
          val outer_left = absval (arith_mult (left, factor))
          val left_relation = apply_context
            (fn product => arith_greater (product, inner_right)) left_bridge
          val with_outer_left = transport
            "left absolute-product bridge" left_relation inner_relation
          val right_relation = apply_context
            (fn product => arith_greater (outer_left, product)) right_bridge
        in
          transport "right absolute-product bridge"
            right_relation with_outer_left
        end
      fun equality_pair first second =
        let
          val (left1, right1) = dest_abs_equality first
          val (left2, right2) = dest_abs_equality second
          val _ = require_same_type (left1, left2)
          val abs_right1 = #2 (boolSyntax.dest_eq (Thm.concl first))
          val abs_left2 = #1 (boolSyntax.dest_eq (Thm.concl second))
          val first_product = apply_context
            (fn factor => arith_mult (factor, abs_left2)) first
          val second_product = apply_context
            (fn factor => arith_mult (abs_right1, factor)) second
          val product_equality = Thm.TRANS first_product second_product
          val (left_bridge, right_bridge) =
            if Lib.equal (Term.type_of left1) intSyntax.int_ty then
              (Thm.SYM (Drule.SPECL [left1, left2]
                 integerTheory.INT_ABS_MUL),
               Drule.SPECL [right1, right2] integerTheory.INT_ABS_MUL)
            else
              (Drule.SPECL [left1, left2] realTheory.ABS_MUL,
               Thm.SYM (Drule.SPECL [right1, right2]
                 realTheory.ABS_MUL))
          val result = Thm.TRANS left_bridge
            (Thm.TRANS product_equality right_bridge)
        in result end
      fun strict_equal_pair
          (strict, left, right, equality, nonzero, factor,
           matching_factor) =
        (require_same_type (left, factor);
        if Lib.equal (Term.type_of left) intSyntax.int_ty then
          let
            val assumptions = Thm.CONJ strict
              (Thm.CONJ equality nonzero)
            val rule = Drule.SPECL
              [left, right, factor, matching_factor]
              HolSmtTheory.smt_int_abs_mul_gt
          in
            Thm.MP rule assumptions
          end
        else
          let
            val positive = transport "real absolute nonzero"
              (Drule.SPECL [factor] realTheory.ABS_NZ) nonzero
            val scaled_equivalence = Thm.MP
              (Drule.SPECL
                [absval right, absval left, absval factor]
                realTheory.REAL_LT_RMUL)
              positive
            val scaled_less = transport "positive real scaling"
              scaled_equivalence
              (greater_as_less (left, right) strict)
            val scaled = less_as_greater
              (arith_mult (absval left, absval factor),
               arith_mult (absval right, absval factor)) scaled_less
            val replace_right_factor = apply_context
              (fn right_factor =>
                arith_greater
                  (arith_mult (absval left, absval factor),
                   arith_mult (absval right, right_factor)))
              equality
            val inner = transport "equal real factor"
              replace_right_factor scaled
          in
            wrap_strict_products
              (left, right, factor, matching_factor, inner)
          end)
      fun strict_strict_pair
          (first, left, right, second, factor, matching_factor) =
        let
          val _ = require_same_type (left, factor)
          val first_less = greater_as_less (left, right) first
          val second_less = greater_as_less
            (factor, matching_factor) second
          val assumptions = Thm.CONJ (abs_nonnegative right)
            (Thm.CONJ (abs_nonnegative matching_factor)
              (Thm.CONJ first_less second_less))
          val rule =
            if Lib.equal (Term.type_of left) intSyntax.int_ty then
              Drule.SPECL
                [absval right, absval left, absval matching_factor,
                 absval factor]
                integerTheory.INT_LT_MUL2
            else
              Drule.SPECL
                [absval right, absval left, absval matching_factor,
                 absval factor]
                realTheory.REAL_LT_MUL2
          val inner_less = Thm.MP rule assumptions
          val inner = less_as_greater
            (arith_mult (absval left, absval factor),
             arith_mult (absval right, absval matching_factor)) inner_less
        in
          wrap_strict_products
            (left, right, factor, matching_factor, inner)
        end
      fun direct_relation theorem =
        if Lib.can dest_abs_greater theorem then
          let val (left, right) = dest_abs_greater theorem
          in DirectAbsGt
            {theorem = theorem, left = left, right = right}
          end
        else
          let val (left, right) = dest_abs_equality theorem
          in DirectAbsEq
            {theorem = theorem, left = left, right = right}
          end
      fun malformed_strict_tail () =
        raise ERR "arith_mult_abs_comparison"
          "expected |t| > |s| or (|t| = |s| and t <> 0)"
      fun dest_guarded_equality theorem =
        let
          val _ = boolSyntax.dest_conj (Thm.concl theorem)
          val equality = Thm.CONJUNCT1 theorem
          val nonzero = Thm.CONJUNCT2 theorem
          val (left, right) = dest_abs_equality equality
          val expected_zero = zero left
          val (guard_left, guard_right) =
            boolSyntax.dest_eq (boolSyntax.dest_neg (Thm.concl nonzero))
        in
          (equality, nonzero, left, right, expected_zero,
           guard_left, guard_right)
        end
        handle Feedback.HOL_ERR _ => malformed_strict_tail ()
      fun strict_tail_relation theorem =
        if Lib.can dest_abs_greater theorem then
          let val (left, right) = dest_abs_greater theorem
          in StrictAbsGt
            {theorem = theorem, left = left, right = right}
          end
        else if Lib.can dest_abs_equality theorem then
          raise ERR "arith_mult_abs_comparison"
            "strict mode requires a nonzero side condition on equal factors"
        else
          let
            val (equality, nonzero, left, right, expected_zero,
                 guard_left, guard_right) = dest_guarded_equality theorem
            val oriented_nonzero =
              if Term.aconv guard_left left andalso
                 Term.aconv guard_right expected_zero
              then nonzero
              else if Term.aconv guard_left expected_zero andalso
                      Term.aconv guard_right left
              then
                let
                  val expected = boolSyntax.mk_eq (left, expected_zero)
                  val symmetry = Thm.SYM (Thm.ASSUME expected)
                  val contradiction = Thm.MP (Thm.NOT_ELIM nonzero)
                    symmetry
                in
                  Thm.NOT_INTRO (Thm.DISCH expected contradiction)
                end
              else raise ERR "arith_mult_abs_comparison"
                "nonzero side condition does not match its left factor"
          in
            StrictAbsEqNonzero
              {equality = equality, nonzero = oriented_nonzero,
               left = left, right = right}
          end
      fun equality_fold (theorem, result) = equality_pair result theorem
      fun strict_fold (theorem, (result, left, right)) =
        case strict_tail_relation theorem of
          StrictAbsGt
            {theorem, left = factor, right = matching_factor} =>
            (strict_strict_pair
               (result, left, right, theorem, factor, matching_factor),
             arith_mult (left, factor),
             arith_mult (right, matching_factor))
        | StrictAbsEqNonzero
            {equality, nonzero, left = factor,
             right = matching_factor} =>
            (strict_equal_pair
               (result, left, right, equality, nonzero, factor,
                matching_factor),
             arith_mult (left, factor),
             arith_mult (right, matching_factor))
    in
      case prems of
        [] => raise ERR "arith_mult_abs_comparison"
          "expected at least one absolute-value factor premise"
      | first :: rest =>
          let
            val first_relation = direct_relation first
              handle Feedback.HOL_ERR _ =>
                raise ERR "arith_mult_abs_comparison"
                  "first premise must be |t1| = |s1| or |t1| > |s1|"
          in
            case first_relation of
              DirectAbsEq _ => List.foldl equality_fold first rest
            | DirectAbsGt {left, right, ...} =>
                #1 (List.foldl strict_fold (first, left, right) rest)
          end
    end

  fun arith_zero tm =
    let val _ = intSyntax.mk_geq (tm, intSyntax.zero_tm)
    in intSyntax.zero_tm end
    handle Feedback.HOL_ERR _ => realSyntax.zero_tm

  fun replay_arith_max_geq1 args =
    case args of
      [left, right] =>
        let
          val maximum = boolSyntax.mk_cond
            (arith_geq (left, right), left, right)
          val target = boolSyntax.mk_eq
            (arith_geq (maximum, left), boolSyntax.T)
        in
          schematic arith_prove [left, right] target
        end
    | _ => raise ERR "arith-max-geq1" "expected two arithmetic arguments"

  fun replay_arith_max_geq2 args =
    case args of
      [left, right] =>
        let
          val maximum = boolSyntax.mk_cond
            (arith_geq (left, right), left, right)
          val target = boolSyntax.mk_eq
            (arith_geq (maximum, right), boolSyntax.T)
        in
          schematic arith_prove [left, right] target
        end
    | _ => raise ERR "arith-max-geq2" "expected two arithmetic arguments"

  fun replay_arith_min_lt2 args =
    case args of
      [left, right] =>
        let
          val minimum = boolSyntax.mk_cond
            (arith_less (left, right), left, right)
          val target = boolSyntax.mk_eq
            (arith_leq (minimum, right), boolSyntax.T)
        in
          schematic arith_prove [left, right] target
        end
    | _ => raise ERR "arith-min-lt2" "expected two arithmetic arguments"

  fun replay_arith_int_geq_tighten (integer, real_bound, rounded) =
    let
      fun real_of_int_leq (left, right) =
        let
          val target = boolSyntax.mk_eq
            (realSyntax.mk_leq (intrealSyntax.mk_real_of_int left,
              intrealSyntax.mk_real_of_int right),
             intSyntax.mk_leq (left, right))
        in
          Drule.INST_TY_TERM
            (Term.match_term (Thm.concl intrealTheory.real_of_int_le) target)
            intrealTheory.real_of_int_le
        end
      val left = realSyntax.mk_geq
        (intrealSyntax.mk_real_of_int integer, real_bound)
      val right = intSyntax.mk_geq (integer, rounded)
      val not_right = boolSyntax.mk_neg right
      val predecessor = intSyntax.mk_minus (rounded, intSyntax.one_tm)
      val integer_at_most_predecessor = Tactical.TAC_PROOF
        (([not_right], intSyntax.mk_leq (integer, predecessor)),
         intLib.ARITH_TAC)
      val real_at_most_predecessor = Thm.EQ_MP (Thm.SYM
        (real_of_int_leq (integer, predecessor)))
        integer_at_most_predecessor
      val left_normalization = Conv.REWR_CONV realTheory.real_ge left
      val bound_lt_real_predecessor = Tactical.TAC_PROOF
        (([], realSyntax.mk_less
          (intrealSyntax.mk_real_of_int predecessor, real_bound)),
         Tactical.THEN
           (bossLib.SIMP_TAC (bossLib.srw_ss()) [realTheory.real_div],
            Tactic.CONV_TAC RealField.REAL_RAT_REDUCE_CONV))
      val q_at_integer = Thm.EQ_MP left_normalization (Thm.ASSUME left)
      val q_at_most_predecessor = Drule.PROVE_HYP q_at_integer
        (Drule.PROVE_HYP real_at_most_predecessor
          (Tactical.TAC_PROOF
            (([Thm.concl q_at_integer, Thm.concl real_at_most_predecessor],
              realSyntax.mk_leq (real_bound,
                intrealSyntax.mk_real_of_int predecessor)),
             metisLib.METIS_TAC [realTheory.REAL_LE_TRANS])))
      val no_q_at_most_predecessor = Drule.PROVE_HYP
        bound_lt_real_predecessor
        (Tactical.TAC_PROOF
          (([Thm.concl bound_lt_real_predecessor],
            boolSyntax.mk_neg (Thm.concl q_at_most_predecessor)),
           metisLib.METIS_TAC [realTheory.REAL_NOT_LE]))
      val contradiction = Thm.MP (Thm.NOT_ELIM no_q_at_most_predecessor)
        q_at_most_predecessor
      val forward = Thm.DISCH left
        (Thm.MP (Thm.SPEC right HolSmtTheory.NOT_NOT_ELIM)
          (Thm.NOT_INTRO (Thm.DISCH not_right contradiction)))
      val right_normalization = Conv.REWR_CONV integerTheory.int_ge right
      val real_at_least_rounded = Thm.EQ_MP (Thm.SYM
        (real_of_int_leq (rounded, integer)))
        (Thm.EQ_MP right_normalization (Thm.ASSUME right))
      val bound_at_most_rounded = Tactical.TAC_PROOF
        (([], realSyntax.mk_leq
          (real_bound, intrealSyntax.mk_real_of_int rounded)),
         Tactical.THEN
           (bossLib.SIMP_TAC (bossLib.srw_ss()) [realTheory.real_div],
            Tactic.CONV_TAC RealField.REAL_RAT_REDUCE_CONV))
      val reverse = Thm.DISCH right
        (Thm.EQ_MP (Thm.SYM left_normalization)
          (Drule.PROVE_HYP bound_at_most_rounded
            (Drule.PROVE_HYP real_at_least_rounded
              (Tactical.TAC_PROOF
                (([Thm.concl bound_at_most_rounded,
                   Thm.concl real_at_least_rounded],
                  boolSyntax.rhs (Thm.concl left_normalization)),
                 metisLib.METIS_TAC [realTheory.REAL_LE_TRANS])))))
    in Drule.IMP_ANTISYM_RULE forward reverse end
    handle Feedback.HOL_ERR holerr =>
      raise ERR "arith-int-geq-tighten" (Feedback.message_of holerr)
    | exn => raise ERR "arith-int-geq-tighten" (General.exnMessage exn)

  fun replay_arith_rule_schema name args =
    if name = "arith-int-geq-tighten" then
      (case args of
         [integer, real_bound, rounded] =>
           replay_arith_int_geq_tighten (integer, real_bound, rounded)
       | _ => raise ERR name "unsupported CPC arithmetic rule argument shape")
    else if name = "arith-elim-lt" then
      (case args of
         [left, right] => Drule.SPECL [left, right]
           (if Lib.equal (Term.type_of left) intSyntax.int_ty then
              HolSmtTheory.smt_int_elim_lt
            else HolSmtTheory.smt_real_elim_lt)
       | _ => raise ERR name "unsupported CPC arithmetic rule argument shape")
    else let
      val target =
        case (name, args) of
          ("arith_poly_norm", [eq]) => eq
        | ("arith-elim-leq", [left, right]) =>
            boolSyntax.mk_eq (arith_leq (left, right),
              arith_geq (right, left))
        | ("arith-elim-gt", [left, right]) =>
            boolSyntax.mk_eq (arith_greater (left, right),
              boolSyntax.mk_neg (arith_geq (right, left)))
        | ("arith-leq-norm", [left, right]) =>
            boolSyntax.mk_eq (intSyntax.mk_leq (left, right),
              boolSyntax.mk_neg (intSyntax.mk_geq
                (left, intSyntax.mk_plus (right, intSyntax.one_tm))))
        | ("arith-eq-elim-int", [left, right]) =>
            boolSyntax.mk_eq
              (boolSyntax.mk_eq (left, right),
               boolSyntax.mk_conj
                 (intSyntax.mk_geq (left, right), intSyntax.mk_leq (left, right)))
        | ("arith-geq-norm1-int", [left, right]) =>
            boolSyntax.mk_eq (intSyntax.mk_geq (left, right),
              intSyntax.mk_geq
                (intSyntax.mk_minus (left, right), intSyntax.zero_tm))
        | ("arith-geq-norm1-real", [left, right]) =>
            boolSyntax.mk_eq (realSyntax.mk_geq (left, right),
              realSyntax.mk_geq
                (realSyntax.mk_minus (left, right), realSyntax.zero_tm))
        | ("arith-geq-tighten", [left, right]) =>
            boolSyntax.mk_eq
              (boolSyntax.mk_neg (intSyntax.mk_geq (left, right)),
               intSyntax.mk_geq
                 (right, intSyntax.mk_plus (left, intSyntax.one_tm)))
        | _ => raise ERR name "unsupported CPC arithmetic rule argument shape"
    in
      if name = "arith_poly_norm" then
        (profile "CPC(rung:arith/poly_norm_projection)"
           SmtArithProve.prove_polynomial_projection target
         handle error as Feedback.HOL_ERR detail =>
           (* Exact occurrence transport can need the enclosing step retry. *)
           if SmtResource.is_limit detail then raise error
           else profile "CPC(rung:arith/poly_norm_canonical)"
             SmtReplayCanon.arith_poly_norm_prove
               SmtArithProve.prove_with_cases target)
      else if name = "arith-leq-norm" then
        let
          val (left, right) = boolSyntax.dest_eq target
          val le_lt = Conv.REWR_CONV integerTheory.INT_LE_LT1 left
          val not_ge = Conv.THENC
            (Conv.RAND_CONV (Conv.REWR_CONV integerTheory.int_ge),
             Conv.REWR_CONV integerTheory.INT_NOT_LE) right
        in Thm.TRANS le_lt (Thm.SYM not_ge) end
      else arith_prove target
    end

  fun replay_arith_rule name args =
    if name = "arith-int-geq-tighten" orelse name = "arith_poly_norm" then
      replay_arith_rule_schema name args
    else
      let
        val variables = List.map (Term.genvar o Term.type_of) args
        val theorem = replay_arith_rule_schema name variables
      in observed_inst (ListPair.mapEq (fn (variable,operand) =>
        {redex=variable,residue=operand}) (variables,args)) theorem end

  (* Couple arithmetic relation rewrites to the exact syntax constructed by
     the successful semantic rule.  In particular, ARITH_EQ_ELIM_INT creates
     a binary conjunction here; recording that boundary is construction, not
     recovery from the erased HOL term or from a producer-name lookup. *)
  fun replay_arith_rule_result name
      (located_args : located_term list) =
    let
      val args = List.map (fn located => #term located) located_args
      val theorem = replay_arith_rule name args
      val provenance =
        case (name, located_args) of
          ("arith_poly_norm", [target]) => #provenance target
        | ("arith-eq-elim-int", [left, right]) =>
            let
              val left_provenance = #provenance left
              val right_provenance = #provenance right
            in
              EqualityProvenance
                (EqualityProvenance
                   (left_provenance, right_provenance),
                 ConjunctionProvenance
                   (ArithReductionConjunction,
                    [AtomicProvenance, AtomicProvenance]))
            end
        | _ => conjunction_free_semantic_provenance
            ("arithmetic relation rewrite contains an exact conjunction")
            (Thm.concl theorem)
    in
      exact_result provenance theorem
    end

  (* A constant Boolean array is {} or UNIV, whose value at an index does
     not depend on the index, so when the value is T or F the index is
     abstracted.  Any other value can mention the index, and any other
     constant array is an abstraction, whose opening copies its body, so
     those go to the simplifier whole. *)
  fun replay_arrays_select_const args =
    case args of
      [target] =>
        let
          val operands =
            case Lib.total boolSyntax.dest_eq target of
              SOME (left, value) =>
                (case Lib.total Term.dest_comb left of
                   SOME (array, index) =>
                     if (Term.same_const array pred_setSyntax.empty_tm
                         orelse
                         Term.same_const array pred_setSyntax.univ_tm)
                        andalso
                        (Term.same_const value boolSyntax.T orelse
                         Term.same_const value boolSyntax.F)
                     then [index] else []
                 | NONE => [])
            | NONE => []
          fun prove goal = Tactical.TAC_PROOF (([], goal),
            bossLib.SIMP_TAC boolSimps.bool_ss
              [pred_setTheory.EMPTY_DEF, pred_setTheory.UNIV_DEF,
               combinTheory.K_THM])
        in
          schematic prove operands target
        end
    | _ => raise ERR "arrays-select-const" "expected one equality"

  (* Compact CPC omits the conclusion of the read-over-write rules and gives
     only the selected update term.  Reconstruct the equality specified by
     the rule before handing it to the bounded, kernel-checked array prover. *)
  fun replay_arrays_read_over_write name prems args =
    let
      fun selected_update selected =
        let
          val (updated, selected_index) = Term.dest_comb selected
          val ((stored_index, stored_value), array) =
            combinSyntax.dest_update_comb updated
        in
          (selected_index, stored_index, stored_value, array)
        end
        handle Feedback.HOL_ERR _ =>
          raise ERR name "expected a select from a stored array"
      fun omitted_target () =
        case args of
          [selected] =>
            let
              val (selected_index, stored_index, stored_value, array) =
                selected_update selected
              val right =
                if name = "arrays_read_over_write_1" then
                  if Term.aconv selected_index stored_index then stored_value
                  else raise ERR name "select and store indices differ"
                else
                  Term.mk_comb (array, selected_index)
            in
              boolSyntax.mk_eq (selected, right)
            end
        | _ => raise ERR name "expected one selected update term"
    in
      prove_from_prems SmtArrayProve.array_steered prems (omitted_target ())
    end

  val ite_rewrite_laws =
    let
      fun generalize law =
        Thm.GENL (Term.free_vars_lr (Thm.concl law)) law
      val cond_clauses =
        Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.COND_CLAUSES)
      val bool_clauses = Drule.CONJUNCTS boolTheory.COND_BOOL_CLAUSES
      val else_true = Conv.RIGHT_CONV_RULE
        (Conv.REWR_CONV boolTheory.IMP_DISJ_THM)
        (Drule.SPEC_ALL (List.nth (bool_clauses, 1)))
    in
      List.map (fn (name, law) => (name, Library.specialised_law law))
        [("ite-true-cond", generalize (List.nth (cond_clauses, 0))),
         ("ite-false-cond", generalize (List.nth (cond_clauses, 1))),
         ("ite-not-cond", generalize HolSmtTheory.COND_NEG),
         ("ite-eq-branch", boolTheory.COND_ID),
         ("ite-then-lookahead", HolSmtTheory.cond_then_lookahead),
         ("ite-else-lookahead", generalize HolSmtTheory.r024),
         ("ite-then-neg-lookahead", HolSmtTheory.cond_then_neg_lookahead),
         ("ite-else-neg-lookahead", HolSmtTheory.cond_else_neg_lookahead),
         ("ite-then-true", List.nth (bool_clauses, 0)),
         ("ite-then-false", List.nth (bool_clauses, 2)),
         ("ite-else-false", List.nth (bool_clauses, 3)),
         ("ite-else-true", generalize else_true),
         ("ite-then-lookahead-self", HolSmtTheory.cond_then_lookahead_self),
         ("ite-else-lookahead-self", HolSmtTheory.cond_else_lookahead_self),
         ("ite-then-lookahead-not-self",
          HolSmtTheory.cond_then_lookahead_not_self),
         ("ite-else-lookahead-not-self",
          HolSmtTheory.cond_else_lookahead_not_self),
         ("ite-expand", boolTheory.COND_EXPAND)]
    end

  fun replay_ite_rewrite name prems (args : located_term list) =
    let
      val law as (variables, schematic) = Lib.assoc name ite_rewrite_laws
      val _ = if null prems andalso length args = length variables then ()
        else raise ERR name
          ("expected no premises and " ^ Int.toString (length variables) ^
           " arguments")
      val equality = Library.law_specl law (List.map #term args)
      val (_, _, operand_type) = boolSyntax.dest_eq_ty (Thm.concl equality)
      val theorem = if operand_type = reglan_ty
        then Drule.MATCH_MP smtstringTheory.reglan_eq_imp_equiv equality
        else equality
      val slots = ListPair.zip (variables, List.map #provenance args)
      (* Recover the fixed law's constructors and reuse the parsed
         occurrences at its holes. HOL terms erase binder-block boundaries. *)
      fun provenance term =
        case List.find (fn (variable, _) => Term.aconv variable term) slots of
          SOME (_, source) => source
        | NONE =>
            case boolSyntax.strip_comb term of
              (_, []) => AtomicProvenance
            | (head, operands) =>
                case (#Name (Term.dest_thy_const head),
                      List.map provenance operands) of
                  ("=", [left, right]) => EqualityProvenance (left, right)
                | ("COND", parts) => ApplicationProvenance ("ite", parts)
                | ("~", parts) => ApplicationProvenance ("not", parts)
                | ("\\/", parts) => ApplicationProvenance ("or", parts)
                | ("/\\", parts) =>
                    ConjunctionProvenance (ParsedConjunction, parts)
                | _ => raise ERR name "unexpected conditional law constructor"
    in exact_result (provenance (Thm.concl schematic)) theorem end

  (* cvc5 can emit a TRUST_THEORY_REWRITE equating its unconstrained
     division-by-zero term with HOL's total division.  That equality is not
     valid for smt_rdiv, so never assert it.  Return only a reflexive theorem
     for this exact shape; irrelevant congruence branches discard reflexive
     premises, while any proof that actually needs the rewrite still fails. *)
  val smtfp_eq_components_law = smtfloatTheory.smtfp_eq_components

  val fp_canonical_fact_laws = ThreadCell.new (fn () =>
    (Redblackmap.mkDict Type.compare :
      (Type.hol_type, Term.term * Thm.thm) Redblackmap.dict))
  val fp_atom_lowerings = ThreadCell.new (fn () =>
    (Redblackmap.mkDict Term.compare :
      (Term.term, Thm.thm) Redblackmap.dict))
  val fp_boolean_atom_normalizations = ThreadCell.new (fn () =>
    (Redblackmap.mkDict Term.compare :
      (Term.term, Thm.thm) Redblackmap.dict))
  val fp_atom_bridge_laws = ThreadCell.new (fn () => ([] : Thm.thm list))

  val rounding_partition_law =
    smtfloatReplayRoundingTheory.smtfp_rounding_onehot

  (* Eliminate Boolean enum cases without opening the actual mode source.
     Unlike the pack-based law, this shares exactly the one-hot atoms used
     by rounding_partition_law. *)
  val rounding_boolean_case_law =
    smtfloatReplayRoundingTheory.smtfp_rounding_bool_case

  fun word_circuit_leaf_rewrites () =
    List.map Conv.REWR_CONV
      [HolSmtTheory.xor_def,
       fcpTheory.COND_COMPONENT,
       smtfloatReplayRoundingTheory.word_and_index0,
       smtfloatReplayRoundingTheory.word_or_index0,
       smtfloatReplayRoundingTheory.word_xor_index0,
       smtfloatReplayRoundingTheory.word_1comp_index0,
       smtfloatReplayRoundingTheory.word_compare_index,
       smtfloatReplayRoundingTheory.smtfp_pack_rounding_index,
       smtfloatReplayRoundingTheory.word1_eq_index,
       smtfloatReplayRoundingTheory.word1_cond_index,
       smtfloatReplayRoundingTheory.word_add_one_index0,
       smtfloatReplayRoundingTheory.word_add_one_twice_index0,
       smtfloatReplayRoundingTheory.word1_minus_index,
       smtfloatReplayRoundingTheory.word1_neg_minus_index]

  (* The same leaf laws/ground rung, now on admitted typed frontiers rather
     than on a realized word residue. No caller operand enters EVAL/matching. *)
  fun word_circuit_node_conversion () =
    let
      val rewrites = word_circuit_leaf_rewrites ()
      fun ground term =
        if SmtResource.dag_nodes_up_to 33 term>32 orelse
            not (null (Term.free_vars term)) then raise Conv.UNCHANGED
        else
          let
            val sizes = Conv.QCONV (Conv.DEPTH_CONV wordsLib.SIZES_CONV) term
            val sized = boolSyntax.rhs (Thm.concl sizes)
            val evaluated = SmtResource.with_bitblast_step_time
              "cpc-trust-fp-ground-leaf" (Conv.QCONV bossLib.EVAL) sized
            val theorem = Thm.TRANS sizes evaluated
          in if Term.aconv term (boolSyntax.rhs (Thm.concl theorem)) then
              raise Conv.UNCHANGED else theorem end
      fun convert term =
        (SmtResource.or_else
           (fn () =>
             (Conv.FIRST_CONV rewrites term
              handle Conv.UNCHANGED => ground term
                   | Feedback.HOL_ERR _ => ground term))
           (fn () => raise Conv.UNCHANGED))
    in convert end

  fun normalize_fp_word_data_using retained sources node_conversion term =
    (* Use the local-law path for large circuits, even when every input
       is a variable. Only that path can retry a budgeted graph import.
       A small DAG can also have an enormous unfolded word circuit. *)
    let
      val variables = List.all Term.is_var sources
      val limit = SmtResource.max_skeleton_replay_dag_nodes
    in
      if SmtResource.dag_nodes_up_to limit term > limit orelse
         (not variables andalso
          not (Option.isSome (SmtReplayImport.bounded_raw_size
            SmtResource.max_bitblast_term_nodes term))) then
        retained sources (fn node => node_conversion node
          handle SmtFpGraph.Declined _ => raise Conv.UNCHANGED) term
      else if variables then
        SmtWordGraph.normalize_with_node_conversion node_conversion term
      else SmtWordGraph.normalize_with_node_conversion_stopping
        sources node_conversion term
    end

  val normalize_fp_word_data = normalize_fp_word_data_using
    SmtWordGraph.normalize_retaining_sources_with_node_conversion

  (* Choice operands are data. Use the same admission bound as binder
     opening, separately from the limit on the circuit being compared. *)
  fun fp_source_limit source =
    if boolSyntax.is_select source then SmtResource.max_bv_replay_term_nodes
    else SmtResource.max_bitblast_term_nodes

  (* Checking the type annotations and binder size of an opaque source
     can dominate a bridge proof. Within one candidate assignment the
     same immutable operands recur in several circuits. Share completed
     checks by physical identity, never the result of a comparison. *)
  fun new_source_checks () =
    let
      val signature_at_entry = SmtSkeletonProve.cache_signature ()
      val checked = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 1, plateau = 4093}
      fun live () =
        SmtSkeletonProve.cache_signature_matches signature_at_entry
    in fn source => fn check =>
      case if live () then SmtPointerTable.lookup checked source else NONE of
        SOME admitted => admitted
      | NONE =>
          let
            val admitted : bool = check ()
            val _ = if live () andalso SmtPointerTable.size checked <
                         SmtResource.max_bitblast_term_nodes then
              SmtPointerTable.insert checked source admitted else ()
          in admitted end
    end

  val fp_source_checks = ThreadCell.new
    (fn () => NONE : (Term.term -> (unit -> bool) -> bool) option)

  fun source_checks () =
    case !(fp_source_checks ()) of
      SOME check => check
    | NONE => new_source_checks ()

  fun admitted_source_alpha admitted left right =
    if admitted left andalso admitted right then
      (* ALPHA already checks alpha-convertibility. In particular, do not
         traverse large opaque binder bodies twice on a successful pair.
         Keep admission outside this handler: even an identical admission
         error must propagate from its original gate. *)
      (SOME (Thm.ALPHA left right)
       handle Feedback.HOL_ERR detail =>
         if Feedback.top_structure_of detail = "Thm" andalso
            Feedback.top_function_of detail = "ALPHA" andalso
            Feedback.message_of detail = "Terms not alpha-convertible"
         then NONE else raise Feedback.HOL_ERR detail)
    else NONE

  fun prove_boolean_circuit_tautology_using on_model sources goal =
    (* Boolean equality already has a checked circuit gate. Compile it once,
       including both directions, rather than replaying two complete graphs. *)
    let
      val circuit_started = Time.now ()
      fun circuit_trace stage =
        if cpc_trace_full () then
          (Feedback.HOL_MESG ("CPC FP circuit: " ^ stage ^ " elapsed=" ^
             Time.toString (Time.- (Time.now (),circuit_started)));
           TextIO.flushOut TextIO.stdOut)
        else ()
      val _ = circuit_trace "begin"
      fun circuit_monitor stage conversion term =
        let
          val _ = circuit_trace (stage ^ " begin")
          val outcome = Exn.capture conversion term
          val _ = circuit_trace (stage ^ " end")
        in Exn.release outcome end
      val circuit_admission =
        SmtSkeletonProve.new_type_admission_context ()
      val hash_count = ref 0
      val gate_count = ref 0
      val leaf_count = ref 0
      val memo = Array.array
        (boolean_dag_bucket_count,
         [] : (Term.term * Term.term) list)
      val leaves = Array.array
        (boolean_dag_bucket_count,
         [] : (Term.term * Term.term) list)
      val active = Array.array
        (boolean_dag_bucket_count,
         [] : (Term.term * unit) list)
      (* Shallow hashes cluster independently expanded word circuits with
         the same operator prefix.  Memoize a whole-DAG hash instead, so
         each physical application is visited once.  Abstractions stay
         opaque, making the hash independent of binder names without
         opening binders.  Hashes select buckets only: every structural
         reuse still requires exact alpha-equivalence. *)
      val hashes = Array.array
        (boolean_dag_bucket_count, [] : (Term.term * int) list)
      fun bucket_index term =
        let val index = SmtReplayImport.pointer_bucket
              4 boolean_dag_bucket_count term in
          case List.find (fn (saved, _) => Portable.pointer_eq (saved, term))
              (Array.sub (hashes, index)) of
            SOME (_, hash) => hash
          | NONE =>
              let
                val hash =
                  if Term.is_comb term then
                    (41 * bucket_index (Term.rator term) +
                     67 * bucket_index (Term.rand term) + 31) mod
                    boolean_dag_bucket_count
                  else boolean_dag_term_hash 0 term
                val _ = Array.update (hashes, index,
                  (term, hash) :: Array.sub (hashes, index))
                val _ = hash_count := !hash_count + 1
                val _ = if !hash_count mod 1000 = 0 then circuit_trace
                    ("hashed=" ^ Int.toString (!hash_count)) else ()
              in hash end
        end
      (* These are optional semantic memo hits, not permission for native
         alpha conversion on a realized circuit. Compare application pairs
         once, compare admitted compact Type IDs at atoms, and leave binders
         opaque. A missed hit merely constructs another checked gate. *)
      val equal_pairs = Array.array
        (boolean_dag_bucket_count,[] : (Term.term * Term.term) list)
      val equal_pair_count = ref 0
      val compare_maximum = SmtResource.max_bitblast_term_nodes
      exception CircuitCompareLimit
      (* Different native INST occurrences may retain alpha-equal choice
         sources with different binder pointers. They remain DATA leaves:
         admit only the existing bounded source-identity operation, then
         retain its checked ALPHA proof. Never normalize/open their bodies
         as word programs, and never identify independent source choices. *)
      val source_equalities = Array.array
        (boolean_dag_bucket_count,
         [] : (Term.term * Term.term * Thm.thm option) list)
      val source_equality_count = ref 0
      val check_source = source_checks ()
      fun admitted_source source = check_source source (fn () =>
        Option.isSome (#raw_size circuit_admission
          (fp_source_limit source) source) andalso
        (#admit_abstraction circuit_admission
          "cpc-fp-opaque-source-identity" source; true))
      fun source_occurrence term = List.exists
        (fn source => Portable.pointer_eq (source,term)) sources
      fun source_equality left right =
        if not ((source_occurrence left andalso source_occurrence right)
            orelse (List.null sources andalso
              Term.is_abs left andalso Term.is_abs right)) then
          NONE
        else
          let
            val index = (bucket_index left + 41 * bucket_index right)
              mod boolean_dag_bucket_count
          in case List.find (fn (l,r,_) =>
              Portable.pointer_eq (left,l) andalso
              Portable.pointer_eq (right,r))
              (Array.sub (source_equalities,index)) of
            SOME (_,_,proof) => proof
          | NONE =>
              let
                val proof = admitted_source_alpha admitted_source left right
                val _ = if !source_equality_count >= compare_maximum then ()
                  else
                    (source_equality_count := !source_equality_count+1;
                     Array.update (source_equalities,index,
                       (left,right,proof) ::
                         Array.sub (source_equalities,index)))
              in proof end
          end
      fun shared_aconv left right =
        let
          val fuel = ref compare_maximum
          fun compare left right =
            if Portable.pointer_eq (left,right) then true
            else
              let
                val _ = if !fuel > 0 then fuel := !fuel - 1
                  else raise CircuitCompareLimit
                val index = (bucket_index left + 41 * bucket_index right)
                  mod boolean_dag_bucket_count
                val known = List.exists (fn (l,r) =>
                  Portable.pointer_eq (l,left) andalso
                  Portable.pointer_eq (r,right)) (Array.sub (equal_pairs,index))
                fun same_type () =
                  #type_id circuit_admission (Term.type_of left) =
                    #type_id circuit_admission (Term.type_of right)
                val equal = known orelse
                  Option.isSome (source_equality left right) orelse
                  if Term.is_comb left andalso Term.is_comb right then
                    compare (Term.rator left) (Term.rator right) andalso
                    compare (Term.rand left) (Term.rand right)
                  else if Term.is_var left andalso Term.is_var right then
                    #1 (Term.dest_var left) = #1 (Term.dest_var right) andalso
                    same_type ()
                  else if Term.is_const left andalso Term.is_const right then
                    Term.same_const left right andalso same_type ()
                  else false
                val _ = if equal andalso not known andalso
                    !equal_pair_count < compare_maximum then
                    (equal_pair_count := !equal_pair_count + 1;
                     Array.update (equal_pairs,index,
                       (left,right)::Array.sub (equal_pairs,index)))
                  else ()
              in equal end
        in compare left right handle CircuitCompareLimit => false end
      fun pointer_lookup table term =
        case List.find (fn (saved, _) =>
            Portable.pointer_eq (saved, term))
            (Array.sub (table, bucket_index term)) of
          SOME (_, result) => SOME result
        | NONE => NONE
      fun alpha_lookup table term =
        case pointer_lookup table term of
          SOME result => SOME result
        | NONE =>
            (case List.find (fn (saved, _) =>
                shared_aconv saved term)
                (Array.sub (table, bucket_index term)) of
               SOME (_, result) => SOME result
             | NONE => NONE)
      fun insert table term result =
        let val index = bucket_index term in
          Array.update
            (table, index,
             (term, result) :: Array.sub (table, index))
        end
      val definitions = ref
        ([] : (Term.term * Term.term * Thm.thm option) list)
      val substitutions = ref
        ([] : {redex : Term.term, residue : Term.term} list)
      fun variable term =
        let
          val result = Term.genvar Type.bool
          val _ = substitutions :=
            {redex = result, residue = term} :: !substitutions
        in result end
      fun leaf term =
        case alpha_lookup leaves term of
          SOME result => result
        | NONE =>
            let
              val result = variable term
              val _ = insert leaves term result
              val _ = leaf_count := !leaf_count + 1
            in result end
      (* SMT Core XOR is a Boolean gate, not an opaque theory atom.  Both
         circuit paths use this checked definition before abstracting leaves. *)
      val circuit_leaf_rewrites =
        (if List.null sources then [] else
           [Conv.REWR_CONV rounding_boolean_case_law,
            (fn term => if boolSyntax.is_eq term then
               Conv.FIRST_CONV
                 [Conv.LAND_CONV (Conv.REWR_CONV
                    smtfloatTheory.smtfp_unpack_pack_rounding),
                  Conv.RAND_CONV (Conv.REWR_CONV
                    smtfloatTheory.smtfp_unpack_pack_rounding)] term
             else Conv.NO_CONV term)]) @
        word_circuit_leaf_rewrites ()
      fun ground_leaf_conversion term =
        if SmtResource.dag_nodes_up_to 33 term > 32 orelse
           not (List.null (Term.free_vars term)) then NONE
        else
          SmtResource.or_else
            (fn () =>
              (let
                 val sizes = Conv.DEPTH_CONV
                   wordsLib.SIZES_CONV term
                   handle Conv.UNCHANGED => Thm.REFL term
                 val sized = boolSyntax.rhs (Thm.concl sizes)
                 val evaluated = SmtResource.with_bitblast_step_time
                   "cpc-trust-fp-ground-leaf" bossLib.EVAL sized
                   handle Conv.UNCHANGED => Thm.REFL sized
                 val theorem = Thm.TRANS sizes evaluated
                 val residue = boolSyntax.rhs (Thm.concl theorem)
               in if Term.aconv term residue then NONE
                  else SOME theorem end))
            (fn () => NONE)
      fun projection_index_conversion term =
        let
          val (_, index) = wordsSyntax.dest_index term
          val _ = SmtResource.dag_nodes_up_to 33 index <= 32 andalso
                  List.null (Term.free_vars index) orelse
            raise Conv.UNCHANGED
          val sizes = Conv.DEPTH_CONV wordsLib.SIZES_CONV index
            handle Conv.UNCHANGED => Thm.REFL index
          val sized = boolSyntax.rhs (Thm.concl sizes)
          val evaluated = SmtResource.with_bitblast_step_time
            "cpc-trust-fp-projection-index" bossLib.EVAL sized
            handle Conv.UNCHANGED => Thm.REFL sized
          val index_theorem = Thm.TRANS sizes evaluated
          val _ = not (Term.aconv index
            (boolSyntax.rhs (Thm.concl index_theorem))) orelse
            raise Conv.UNCHANGED
        in Thm.MK_COMB (Thm.REFL (Term.rator term),
             index_theorem) end
      fun packed_index_conversion term =
        let
          val (word, _) = wordsSyntax.dest_index term
          val (head, _) = boolSyntax.strip_comb word
          val {Thy, Name, ...} = Term.dest_thy_const head
          val _ = Thy = "smtfloat" andalso Name = "smtfp_pack_bv"
            orelse raise Conv.UNCHANGED
        in
          Conv.RATOR_CONV
            (Conv.RAND_CONV
              (Conv.REWR_CONV smtfloatTheory.smtfp_pack_bv_def)) term
        end
      val projection_laws = ref
        ([] : (Term.term * Term.term * Term.term list * Thm.thm) list)
      val structural_count = ref 0
      val multiplication_laws = ref ([] : (int * Thm.thm) list)
      val multiplication_words = ref
        ([] : (Term.term * Thm.thm) list)
      fun multiplication_law width =
        case List.find (fn (saved_width, _) => saved_width = width)
            (!multiplication_laws) of
          SOME (_, theorem) => theorem
        | NONE =>
            let
              val _ = if cpc_trace_full () then
                  (Feedback.HOL_MESG
                    ("CPC FP mul law begin width=" ^
                     Int.toString width);
                   TextIO.flushOut TextIO.stdOut)
                else ()
              val schema = Thm.INST_TYPE
                [{redex = Type.alpha,
                  residue = fcpSyntax.mk_int_numeric_type width}]
                blastTheory.BITWISE_MUL
              val evaluated = Conv.CONV_RULE
                (Conv.STRIP_QUANT_CONV
                  (Conv.RHS_CONV bossLib.EVAL)) schema
              val theorem = Conv.CONV_RULE
                (Conv.STRIP_QUANT_CONV
                  (Conv.RHS_CONV
                    (Rewrite.PURE_REWRITE_CONV
                      [wordsTheory.WORD_ADD_0]))) evaluated
              val _ = multiplication_laws :=
                (width, theorem) :: !multiplication_laws
              val _ = if cpc_trace_full () then
                  (Feedback.HOL_MESG
                    ("CPC FP mul law done width=" ^
                     Int.toString width);
                   TextIO.flushOut TextIO.stdOut)
                else ()
            in theorem end
      fun multiplication_word_law product =
        case List.find (fn (saved, _) =>
            Portable.pointer_eq (saved, product) orelse
            shared_aconv saved product) (!multiplication_words) of
          SOME (_, theorem) => theorem
        | NONE =>
            let
              val (left, _) = wordsSyntax.dest_word_mul product
              val width = fcpSyntax.dest_int_numeric_type
                (wordsSyntax.dim_of left)
              val _ = if cpc_trace_full () then
                  (Feedback.HOL_MESG
                    ("CPC FP mul word begin width=" ^
                     Int.toString width);
                   TextIO.flushOut TextIO.stdOut)
                else ()
              val theorem = Conv.REWR_CONV
                (multiplication_law width) product
              val _ = multiplication_words :=
                (product, theorem) :: !multiplication_words
              val _ = if cpc_trace_full () then
                  (Feedback.HOL_MESG
                    ("CPC FP mul word done width=" ^
                     Int.toString width);
                   TextIO.flushOut TextIO.stdOut)
                else ()
            in theorem end
      fun multiplication_index_conversion term =
        let
          val (product, _) = wordsSyntax.dest_index term
          val theorem = multiplication_word_law product
        in
          Conv.RATOR_CONV (Conv.RAND_CONV (fn _ => theorem)) term
        end
      val mod_bit_laws = ref
        ([] : (int * Arbnum.num * Term.term * Thm.thm) list)
      fun mod_bit_law width index =
        let val numeral = numSyntax.dest_numeral index in
          case List.find (fn (saved_width, saved_index, _, _) =>
              saved_width = width andalso saved_index = numeral)
              (!mod_bit_laws) of
            SOME (_, _, variable, theorem) => (variable, theorem)
          | NONE =>
              let
                val variable = Term.genvar numSyntax.num
                val specialized = Drule.SPECL
                  [index, numSyntax.term_of_int width, variable]
                  smtfloatReplayRoundingTheory.smtfp_bit_mod_pow2
                val (premise, _) = boolSyntax.dest_imp
                  (Thm.concl specialized)
                val proved = Thm.MP specialized
                  (Drule.EQT_ELIM (bossLib.EVAL premise))
                val theorem = Conv.CONV_RULE
                  (Conv.LHS_CONV
                    (Conv.RAND_CONV
                      (Conv.RAND_CONV bossLib.EVAL))) proved
                val _ = mod_bit_laws :=
                  (width, numeral, variable, theorem) :: !mod_bit_laws
              in (variable, theorem) end
        end
      val add_bit_laws = ref
        ([] : (Arbnum.num * Term.term * Term.term * Thm.thm) list)
      fun add_bit_law index =
        let val numeral = numSyntax.dest_numeral index in
          case List.find (fn (saved, _, _, _) => saved = numeral)
              (!add_bit_laws) of
            SOME (_, left, right, theorem) =>
              (left, right, theorem)
          | NONE =>
              let
                val _ = Arbnum.<
                  (numeral, Arbnum.fromInt
                    SmtResource.max_skeleton_replay_dag_nodes) orelse
                  raise Conv.UNCHANGED
                val _ = circuit_trace ("add-bit law begin index=" ^
                  Arbnum.toString numeral)
                val left = Term.genvar numSyntax.num
                val right = Term.genvar numSyntax.num
                val law = Drule.SPECL [index, left, right]
                  smtfloatReplayRoundingTheory.smtfp_bit_add
                val (first, second, input) =
                  case boolSyntax.strip_comb
                      (boolSyntax.rhs (Thm.concl law)) of
                    (_, [_, first, second, input]) =>
                      (first, second, input)
                  | _ => raise Conv.UNCHANGED
                val base = Drule.SPECL [first, second, input]
                  (Thm.CONJUNCT1 blastTheory.BCARRY_def)
                fun next_carry position previous =
                  let
                    val recurrence = Drule.SPECL
                      [numSyntax.term_of_int position,
                       first, second, input]
                      (Thm.CONJUNCT2 blastTheory.BCARRY_def)
                    val indexed = Conv.CONV_RULE
                      (Conv.LHS_CONV
                        (Conv.RATOR_CONV
                          (Conv.RATOR_CONV
                            (Conv.RATOR_CONV
                              (Conv.RAND_CONV
                                numLib.REDUCE_CONV))))) recurrence
                    val carried = Conv.CONV_RULE
                      (Conv.RHS_CONV
                        (Conv.RAND_CONV
                          (Conv.REWR_CONV previous))) indexed
                    val simplified = Conv.CONV_RULE
                      (Conv.RHS_CONV
                        (Conv.REWR_CONV
                          blastTheory.bcarry_def)) carried
                  in
                    Conv.CONV_RULE
                      (Conv.RHS_CONV
                        (Conv.DEPTH_CONV Thm.BETA_CONV)) simplified
                  end
                val carry = List.foldl
                  (fn (position, previous) =>
                    next_carry position previous) base
                  (List.tabulate (Arbnum.toInt numeral, fn i => i))
                val expanded = Conv.CONV_RULE
                  (Conv.RHS_CONV
                    (Conv.REWR_CONV blastTheory.BSUM_def)) law
                val carried = Conv.CONV_RULE
                  (Conv.RHS_CONV
                    (Conv.RAND_CONV
                      (Conv.REWR_CONV carry))) expanded
                val simplified = Conv.CONV_RULE
                  (Conv.RHS_CONV
                    (Conv.REWR_CONV blastTheory.bsum_def)) carried
                val theorem = Conv.CONV_RULE
                  (Conv.RHS_CONV
                    (Conv.DEPTH_CONV Thm.BETA_CONV)) simplified
                val _ = add_bit_laws :=
                  (numeral, left, right, theorem) :: !add_bit_laws
                val _ = circuit_trace "add-bit law complete"
              in (left, right, theorem) end
        end
      fun arithmetic_bit_conversion term =
        let
          val (index, number) = bitSyntax.dest_bit term
          val _ = numSyntax.is_numeral index orelse
            raise Conv.UNCHANGED
        in
          case Lib.total numSyntax.dest_mod number of
            SOME (value, modulus) =>
              let
                val digits = Arbnum.toBinString
                  (numSyntax.dest_numeral modulus)
                val width = String.size digits - 1
                val _ = width > 0 andalso
                  String.sub (digits, 0) = #"1" andalso
                  List.all (fn digit => digit = #"0")
                    (String.explode
                      (String.extract (digits, 1, NONE))) orelse
                  raise Conv.UNCHANGED
                val (variable, law) = mod_bit_law width index
              in observed_inst
                   [{redex = variable, residue = value}] law end
          | NONE =>
              (case Lib.total numSyntax.dest_plus number of
                 SOME (left, right) =>
                   let
                     val (left_var, right_var, law) =
                       add_bit_law index
                   in observed_inst
                        [{redex = left_var, residue = left},
                         {redex = right_var, residue = right}] law
                   end
               | NONE =>
                   if boolSyntax.is_cond number then
                     Conv.REWR_CONV boolTheory.COND_RAND term
                   else raise Conv.UNCHANGED)
        end
      fun multiplication_projection_schema schematic =
        let
          val (product, index) = wordsSyntax.dest_index schematic
          val (left, _) = wordsSyntax.dest_word_mul product
          val width = fcpSyntax.dest_int_numeric_type
            (wordsSyntax.dim_of left)
          val bitwise = multiplication_law width
          val _ = if cpc_trace_full () then
              (Feedback.HOL_MESG
                ("CPC FP mul projection begin index=" ^
                 Library.term_to_string index);
               TextIO.flushOut TextIO.stdOut)
            else ()
          val projected = Conv.RATOR_CONV
            (Conv.RAND_CONV (Conv.REWR_CONV bitwise)) schematic
          val _ = if cpc_trace_full () then
              (Feedback.HOL_MESG
                ("CPC FP mul projection done index=" ^
                 Library.term_to_string index);
               TextIO.flushOut TextIO.stdOut)
            else ()
        in projected end
      fun word_projection_schema term =
        let
          val (word, index) = wordsSyntax.dest_index term
          val _ = numSyntax.is_numeral index orelse
            raise Conv.UNCHANGED
          val (head, arguments) = boolSyntax.strip_comb word
          val {Thy, ...} = Term.dest_thy_const head
          val _ = Thy = "words" orelse
            Thy = "smtfloatReplayWord" orelse
            raise Conv.UNCHANGED
          val _ = circuit_trace ("projection schema " ^
            #Name (Term.dest_thy_const head) ^ " begin")
          (* Priority's count is often a closed DIMINDEX expression, not
             a numeral yet. Keep that bounded scalar data in the local law;
             replacing it by a free hole makes priority lowering decline.
             Unknown/large operands are never declared closed. *)
          fun retained_literal term =
            not (List.null sources) andalso
            (numSyntax.is_numeral term orelse
             Term.type_of term = numSyntax.num andalso
             Option.isSome (#raw_size circuit_admission 32 term) andalso
             (#admit_abstraction circuit_admission
                "cpc-fp-priority-count-data" term;
              List.null (Term.free_vars term)))
          val (variables, law) =
            case List.find (fn (saved_head, saved_index, saved_variables, _) =>
                Term.aconv saved_head head andalso
                Term.aconv saved_index index andalso
                ListPair.allEq (fn (variable,argument) =>
                  not (retained_literal variable) orelse
                  retained_literal argument andalso
                  Term.aconv variable argument) (saved_variables,arguments))
                (!projection_laws) of
              SOME (_, _, saved_variables, saved_law) =>
                (saved_variables, saved_law)
            | NONE =>
                let
                  val variables =
                    List.map (Term.genvar o Term.type_of) arguments
                  val variables = ListPair.mapEq (fn (argument,variable) =>
                    if retained_literal argument then argument else variable)
                    (arguments,variables)
                  val schematic = wordsSyntax.mk_index
                    (Term.list_mk_comb (head, variables), index)
                  val law =
                    (SmtResource.with_bitblast_step_time
                       "cpc-trust-fp-word-projection-schema"
                       SmtFpGraph.lower_words schematic
                     handle Conv.UNCHANGED =>
                       SmtResource.with_resource_step_time
                         "BitVector" "fp-word-mul-projection-schema"
                         multiplication_projection_schema schematic)
                  val _ = projection_laws :=
                    (head, index, variables, law) :: !projection_laws
                in (variables, law) end
          val theorem = observed_inst
            (List.mapPartial (fn (variable,argument) =>
              if retained_literal variable then NONE
              else SOME {redex=variable,residue=argument})
              (ListPair.zip (variables,arguments))) law
          val _ = if wordsSyntax.is_word_mul word andalso
              cpc_trace_full ()
            then
              (Feedback.HOL_MESG
                ("CPC FP mul instantiated index=" ^
                 Library.term_to_string index);
               TextIO.flushOut TextIO.stdOut)
            else ()
          val _ = Term.aconv
            (boolSyntax.lhs (Thm.concl theorem)) term orelse
            raise Conv.UNCHANGED
          val _ = circuit_trace "projection schema complete"
        in theorem end
      val word_bit_laws = ref
        ([] : (Term.term * Term.term * Term.term list * Thm.thm) list)
      fun word_bit_schema term =
        let
          val (index, word) = wordsSyntax.dest_word_bit term
          val _ = numSyntax.is_numeral index orelse
            raise Conv.UNCHANGED
          val (head, arguments) = boolSyntax.strip_comb word
          (* Variable-word projections are primitive circuit atoms too.
             Their guarded word_bit spelling must normalize to the same
             FCP index in the structural path as in the ordinary path. *)
          val _ = Term.is_const head orelse Term.is_var head orelse
            raise Conv.UNCHANGED
          val (variables, law) =
            case List.find (fn (saved_head, saved_index, _, _) =>
                Term.aconv saved_head head andalso
                Term.aconv saved_index index) (!word_bit_laws) of
              SOME (_, _, saved_variables, saved_law) =>
                (saved_variables, saved_law)
            | NONE =>
                let
                  val variables =
                    List.map (Term.genvar o Term.type_of) arguments
                  val schematic = wordsSyntax.mk_word_bit
                    (index, Term.list_mk_comb (head, variables))
                  val law = SmtResource.with_bitblast_step_time
                    "cpc-trust-fp-word-bit-schema"
                    SmtFpGraph.lower_words schematic
                  val _ = word_bit_laws :=
                    (head, index, variables, law) :: !word_bit_laws
                in (variables, law) end
          val theorem = observed_inst
            (ListPair.mapEq (fn (variable, argument) =>
              {redex = variable, residue = argument})
              (variables, arguments)) law
        in theorem end
      val word_relation_laws = ref
        ([] : (Term.term * Term.term list * Thm.thm) list)
      fun word_relation_schema term =
        let
          val (head, arguments) = boolSyntax.strip_comb term
          val _ = List.length arguments = 2 andalso
            wordsSyntax.is_word_type
              (Term.type_of (List.hd arguments)) orelse
            raise Conv.UNCHANGED
          val (variables, law) =
            case List.find (fn (saved_head, _, _) =>
                Term.aconv saved_head head) (!word_relation_laws) of
              SOME (_, saved_variables, saved_law) =>
                (saved_variables, saved_law)
            | NONE =>
                let
                  val variables =
                    List.map (Term.genvar o Term.type_of) arguments
                  val schematic =
                    Term.list_mk_comb (head, variables)
                  val law = SmtResource.with_bitblast_step_time
                    "cpc-trust-fp-word-relation-schema"
                    SmtWordGraph.normalize schematic
                  val _ = word_relation_laws :=
                    (head, variables, law) :: !word_relation_laws
                in (variables, law) end
          val theorem = observed_inst
            (ListPair.mapEq (fn (variable, argument) =>
              {redex = variable, residue = argument})
              (variables, arguments)) law
        in theorem end
      fun structural_leaf_conversion term =
        case ground_leaf_conversion term of
          SOME theorem => SOME theorem
        | NONE =>
            (case if SmtFpGraph.lower_atom_domain term then
                SOME (SmtFpGraph.convert_atom term)
              else NONE of
               SOME theorem => SOME theorem
             | NONE => case
                (if List.null sources then Lib.total
                   (Conv.FIRST_CONV circuit_leaf_rewrites) term
                 else SOME (Conv.FIRST_CONV circuit_leaf_rewrites term)
                   handle Conv.UNCHANGED => NONE
                        | Feedback.HOL_ERR _ => NONE) of
               SOME theorem => SOME theorem
             | NONE =>
               let
                 fun attempt conversion =
                   SOME (Conv.CHANGED_CONV conversion term)
                   handle Conv.UNCHANGED => NONE
                        | SmtFpGraph.Declined _ => NONE
                        | Feedback.HOL_ERR _ => NONE
               in
                 case attempt projection_index_conversion of
                   SOME theorem => SOME theorem
                 | NONE =>
                     (case attempt packed_index_conversion of
                        SOME theorem => SOME theorem
                      | NONE => case attempt
                          multiplication_index_conversion of
                        SOME theorem => SOME theorem
                      | NONE => case attempt
                          arithmetic_bit_conversion of
                        SOME theorem => SOME theorem
                      | NONE => case attempt word_projection_schema of
                        SOME theorem => SOME theorem
                      | NONE =>
                          (case attempt word_bit_schema of
                             SOME theorem => SOME theorem
                           | NONE => attempt word_relation_schema))
               end)
      fun structural_circuit term =
        case alpha_lookup memo term of
          SOME result => result
        | NONE =>
            let
              fun internal_with proof skeleton =
                let
                  val result = variable term
                  val definition = boolSyntax.mk_eq (result, skeleton)
                  val _ = definitions :=
                    (term, definition, proof) :: !definitions
                  val _ = structural_count := !structural_count + 1
                  val _ =
                    if !structural_count mod 1000 = 0 andalso
                       cpc_trace_on () then
                      (Feedback.HOL_MESG
                        ("CPC FP structural nodes=" ^
                         Int.toString (!structural_count));
                       TextIO.flushOut TextIO.stdOut)
                    else ()
                in result end
              fun internal skeleton = internal_with NONE skeleton
              val result =
                if Term.aconv term boolSyntax.T orelse
                   Term.aconv term boolSyntax.F then term
                else if boolSyntax.is_neg term then
                  internal (boolSyntax.mk_neg
                    (structural_circuit (boolSyntax.dest_neg term)))
                else if boolSyntax.is_conj term then
                  let val (left, right) = boolSyntax.dest_conj term
                  in internal (boolSyntax.mk_conj
                    (structural_circuit left,
                     structural_circuit right)) end
                else if boolSyntax.is_disj term then
                  let val (left, right) = boolSyntax.dest_disj term
                  in internal (boolSyntax.mk_disj
                    (structural_circuit left,
                     structural_circuit right)) end
                else if boolSyntax.is_imp term then
                  let val (left, right) = boolSyntax.dest_imp term
                  in internal (boolSyntax.mk_imp
                    (structural_circuit left,
                     structural_circuit right)) end
                else if boolSyntax.is_eq term andalso
                        Term.type_of (#1 (boolSyntax.dest_eq term)) =
                          Type.bool then
                  let val (left, right) = boolSyntax.dest_eq term
                  in internal (boolSyntax.mk_eq
                    (structural_circuit left,
                     structural_circuit right)) end
                else if boolSyntax.is_cond term andalso
                        Term.type_of (#2 (boolSyntax.dest_cond term)) =
                          Type.bool then
                  let
                    val (condition, then_term, else_term) =
                      boolSyntax.dest_cond term
                  in internal (boolSyntax.mk_cond
                    (structural_circuit condition,
                     structural_circuit then_term,
                     structural_circuit else_term)) end
                else
                  (case structural_leaf_conversion term of
                     SOME theorem =>
                       internal_with (SOME theorem)
                         (structural_circuit
                           (boolSyntax.rhs (Thm.concl theorem)))
                   | NONE => leaf term)
              val _ = insert memo term result
            in result end
      fun circuit term =
        case alpha_lookup memo term of
          SOME result => result
        | NONE =>
          if Option.isSome (pointer_lookup active term) then leaf term
          else
            let
              val _ = insert active term ()
              val _ = gate_count := !gate_count + 1
              val _ = if !gate_count mod 1000 = 0 then circuit_trace
                  ("gates=" ^ Int.toString (!gate_count)) else ()
              fun internal_with proof skeleton =
                let
                  val result = variable term
                  val definition = boolSyntax.mk_eq (result, skeleton)
                  val _ = definitions :=
                    (term, definition, proof) :: !definitions
                in result end
              fun internal skeleton = internal_with NONE skeleton
              val result =
                if Term.aconv term boolSyntax.T orelse
                   Term.aconv term boolSyntax.F then term
                else if boolSyntax.is_neg term then
                  internal (boolSyntax.mk_neg
                    (circuit (boolSyntax.dest_neg term)))
                else if boolSyntax.is_conj term then
                  let val (left, right) = boolSyntax.dest_conj term
                  in internal (boolSyntax.mk_conj
                    (circuit left, circuit right)) end
                else if boolSyntax.is_disj term then
                  let val (left, right) = boolSyntax.dest_disj term
                  in internal (boolSyntax.mk_disj
                    (circuit left, circuit right)) end
                else if boolSyntax.is_imp term then
                  let val (left, right) = boolSyntax.dest_imp term
                  in internal (boolSyntax.mk_imp
                    (circuit left, circuit right)) end
                else if boolSyntax.is_eq term andalso
                        Term.type_of (#1 (boolSyntax.dest_eq term)) =
                          Type.bool then
                  let val (left, right) = boolSyntax.dest_eq term
                  in internal (boolSyntax.mk_eq
                    (circuit left, circuit right)) end
                else if boolSyntax.is_cond term andalso
                        Term.type_of (#2 (boolSyntax.dest_cond term)) =
                          Type.bool then
                  let val (condition, then_term, else_term) =
                    boolSyntax.dest_cond term
                  in internal (boolSyntax.mk_cond
                    (circuit condition, circuit then_term,
                     circuit else_term)) end
                else
                  let
                    fun attempt conversion =
                      (* Reflexivity must not hide a later applicable rule. *)
                      SOME (Conv.CHANGED_CONV conversion term)
                      handle Conv.UNCHANGED => NONE
                           | SmtFpGraph.Declined _ => NONE
                           | Feedback.HOL_ERR _ => NONE
                    fun first_conversion [] = NONE
                      | first_conversion (conversion :: rest) =
                          (case attempt conversion of
                             SOME theorem => SOME theorem
                           | NONE => first_conversion rest)
                    fun fcp_shift_conversion current =
                      let
                        val (head, arguments) =
                          boolSyntax.strip_comb current
                        val {Thy, ...} = Term.dest_thy_const head
                        val _ = Thy = "fcp" andalso
                                not (List.null arguments) orelse
                          raise Conv.UNCHANGED
                        val (indexed_head, _) = boolSyntax.strip_comb
                          (List.hd arguments)
                        val {Thy = indexed_theory,
                             Name = indexed_name, ...} =
                          Term.dest_thy_const indexed_head
                        val _ = indexed_theory = "words" orelse
                          raise Conv.UNCHANGED
                        val bitblast = List.exists
                          (fn name => indexed_name = name)
                          ["word_add", "word_lsl_bv", "word_lsr_bv",
                           "word_asr_bv"]
                      in
                        if bitblast then
                          let
                            val _ = Option.isSome
                                (SmtReplayImport.bounded_raw_size
                                  SmtResource.max_skeleton_replay_dag_nodes
                                  current) orelse
                              raise Conv.UNCHANGED
                          in
                            SmtResource.with_bitblast_step_time
                              "cpc-trust-fp-fcp-word-operation"
                              Library.replay_BBLAST_CONV current
                          end
                        else
                          let
                            val law =
                              if indexed_name = "word_lsl" then
                                smtfloatReplayRoundingTheory.word_lsl_index
                              else if indexed_name = "word_lsr" then
                                smtfloatReplayRoundingTheory.word_lsr_index
                              else if indexed_name = "word_asr" then
                                smtfloatReplayRoundingTheory.word_asr_index
                              else raise Conv.UNCHANGED
                            val schema = Drule.SPEC_ALL law
                            val (_, equation) = boolSyntax.dest_imp
                              (Thm.concl schema)
                            val specialized = Drule.INST_TY_TERM
                              (Term.match_term
                                (boolSyntax.lhs equation) current) schema
                            val (bound, _) = boolSyntax.dest_imp
                              (Thm.concl specialized)
                            val width = fcpLib.index_to_num
                              (wordsSyntax.dest_word_type
                                (Term.type_of (List.hd arguments)))
                            val bound_proof = Drule.EQT_ELIM
                              (simpLib.SIMP_CONV bossLib.std_ss
                                [fcpLib.DIMINDEX width] bound)
                          in
                            Thm.MP specialized bound_proof
                          end
                      end
                    val normalized =
                      case first_conversion
                          circuit_leaf_rewrites of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case if SmtFpGraph.lower_atom_domain term then
                          attempt SmtFpGraph.convert_atom
                        else NONE of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case attempt projection_index_conversion of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case attempt packed_index_conversion of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case attempt multiplication_index_conversion of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case attempt arithmetic_bit_conversion of
                        SOME theorem => SOME theorem
                      | NONE =>
                      (* Lower one operator with schematic operands, as in
                         the structural path; do not repeatedly normalize
                         the whole shared word below each projection. *)
                      case attempt word_projection_schema of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case attempt word_relation_schema of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case attempt word_bit_schema of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case attempt
                          (circuit_monitor "word projection normalize"
                            (if List.null sources then
                               SmtWordGraph.normalize_with_node_conversion
                                 SmtFpGraph.convert_word_projection
                             else normalize_fp_word_data sources
                               SmtFpGraph.convert_word_projection)) of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case attempt
                          (circuit_monitor "word normalize"
                            (if List.null sources then SmtWordGraph.normalize
                             else normalize_fp_word_data sources
                               (fn _ => raise Conv.UNCHANGED))) of
                        SOME theorem => SOME theorem
                      | NONE =>
                      case attempt
                          (circuit_monitor "FCP shift" fcp_shift_conversion) of
                        SOME theorem => SOME theorem
                      | NONE =>
                          if SmtResource.dag_nodes_up_to 33 term <= 32 then
                            (case attempt
                                (simpLib.SIMP_CONV
                                  (bossLib.srw_ss()) []) of
                               SOME theorem => SOME theorem
                             | NONE => ground_leaf_conversion term)
                          else NONE
                  in
                    case normalized of
                      SOME theorem =>
                        let
                          val residue = boolSyntax.rhs (Thm.concl theorem)
                          val maximum =
                            SmtResource.max_skeleton_replay_dag_nodes
                          val _ = circuit_trace "frontier admission begin"
                          (* A public physical-DAG scan opens binders. Admit
                             their native range/count work before that scan,
                             not after it. The two original limits stay put. *)
                          val bounded =
                            Option.isSome (#raw_size circuit_admission
                              maximum residue) andalso
                            SmtResource.dag_nodes_up_to (maximum + 1)
                              residue <= maximum
                          val _ = circuit_trace (if bounded then
                            "frontier bounded" else "frontier structural")
                        in
                          if bounded then internal_with (SOME theorem)
                            (circuit residue)
                          else internal_with (SOME theorem)
                            (structural_circuit residue)
                        end
                    | NONE => leaf term
                  end
              val _ = insert memo term result
            in result end
      val _ = circuit_trace "gate lowering begin"
      val root = SmtResource.with_resource_step_time
        "BitVector" "cpc-fp-circuit-lower" circuit goal
      val _ = circuit_trace "gate lowering complete"
      val definitions = List.rev (!definitions)
      fun cnf_definition (_, definition, _) =
        SmtCircuitSat.definition_cnf definition
      val cnf_equivalence = SmtResource.with_resource_step_time
        "BitVector" "cpc-fp-circuit-cnf"
        (fn () => SmtCircuitSat.balanced_equivalences
          (List.map cnf_definition definitions)) ()
      val cnf_body = boolSyntax.rhs (Thm.concl cnf_equivalence)
      val template =
        if List.null definitions then root
        else boolSyntax.mk_imp (cnf_body, root)
      val large_circuit = List.length definitions > 256
      val _ =
        if cpc_trace_on () then
          let
            val leaf_count = Array.foldl
              (fn (bucket, count) => List.length bucket + count)
              0 leaves
            val add_summary =
              if cpc_trace_full () then
                let
                  val terms = Array.foldl
                    (fn (bucket, result) =>
                      List.map Lib.fst bucket @ result) [] leaves
                  fun projection term =
                    let val (word, index) =
                      wordsSyntax.dest_index term
                    in if wordsSyntax.is_word_add word then
                         SOME (term, index)
                       else NONE end
                    handle Feedback.HOL_ERR _ => NONE
                  val projections = List.mapPartial projection terms
                  val numeric = List.length
                    (List.filter (numSyntax.is_numeral o Lib.snd)
                      projections)
                  val bounded = List.length (List.filter
                    (fn (term, _) => Option.isSome
                      (SmtReplayImport.bounded_raw_size
                        SmtResource.max_skeleton_replay_dag_nodes
                        term)) projections)
                  val closed = List.length (List.filter
                    (List.null o Term.free_vars o Lib.snd)
                    projections)
                  fun reduced_numeral (_, index) =
                    let
                      val sizes = Conv.DEPTH_CONV
                        wordsLib.SIZES_CONV index
                        handle Conv.UNCHANGED => Thm.REFL index
                      val sized = boolSyntax.rhs
                        (Thm.concl sizes)
                      val evaluated = bossLib.EVAL sized
                        handle Conv.UNCHANGED => Thm.REFL sized
                    in numSyntax.is_numeral
                      (boolSyntax.rhs (Thm.concl evaluated)) end
                    handle Feedback.HOL_ERR _ => false
                  val reducible = List.length
                    (List.filter reduced_numeral projections)
                  val index_nodes = List.foldl
                    (fn ((_, index), maximum) =>
                      Int.max (maximum,
                        SmtResource.dag_nodes_up_to 257 index))
                    0 projections
                  fun head_name term =
                    let val (head, _) =
                      boolSyntax.strip_comb term
                    in if Term.is_const head then
                         let val {Thy, Name, ...} =
                           Term.dest_thy_const head
                         in Thy ^ "$" ^ Name end
                       else if Term.is_var head then "variable"
                       else "other" end
                  fun label term =
                    let val (head, arguments) =
                      boolSyntax.strip_comb term
                    in if Term.is_const head andalso
                          #Thy (Term.dest_thy_const head) = "fcp"
                       then case arguments of
                          first :: _ => head_name term ^ "[" ^
                            head_name first ^ "]"
                        | _ => head_name term
                       else head_name term end
                  fun count (term, counts) =
                    let
                      val name = label term
                      val prior = case List.find
                          (fn (saved, _) => saved = name) counts of
                          SOME (_, n) => n
                        | NONE => 0
                    in (name, prior + 1) ::
                      List.filter (fn (saved, _) => saved <> name)
                        counts end
                  val classes = List.foldl count [] terms
                  fun multiplication_operands term =
                    let
                      val (word, _) = wordsSyntax.dest_index term
                      val (left, right) =
                        wordsSyntax.dest_word_mul word
                    in SOME (head_name left ^ "*" ^ head_name right)
                    end
                    handle Feedback.HOL_ERR _ => NONE
                  val mul_operands = List.foldl
                    (fn (term, classes) =>
                      case multiplication_operands term of
                        SOME name =>
                          if List.exists (fn saved => saved = name)
                              classes then classes else name :: classes
                      | NONE => classes) [] terms
                  val mul_widths = List.foldl
                    (fn (term, widths) =>
                      let
                        val (word, _) = wordsSyntax.dest_index term
                        val _ = wordsSyntax.is_word_mul word orelse
                          raise Conv.UNCHANGED
                        val width = fcpLib.index_to_num
                          (wordsSyntax.dest_word_type
                            (Term.type_of word))
                      in
                        if List.exists (fn saved => saved = width) widths
                          then widths else width :: widths
                      end
                      handle Feedback.HOL_ERR _ => widths
                           | Conv.UNCHANGED => widths) [] terms
                  val class_text = SmtResource.bounded_text 500
                    (String.concatWith ","
                      (List.map (fn (name, n) =>
                        name ^ "=" ^ Int.toString n) classes))
                  val word_bit_text = String.concatWith ","
                    (List.map (SmtResource.bounded_text 500 o
                      String.translate
                        (fn #"\n" => " " | c => str c) o
                      Library.term_to_string)
                      (List.filter (fn term =>
                        head_name term = "words$word_bit") terms))
                  val variable_bit_text = String.concatWith ","
                    (List.map (SmtResource.bounded_text 120 o
                      Library.term_to_string)
                      (List.filter (fn term =>
                        case boolSyntax.strip_comb term of
                          (head, first :: _) =>
                            head_name head = "fcp$fcp_index" andalso
                            Term.is_var first
                        | _ => false) terms))
                  in
                    " word-add=" ^
                    Int.toString (List.length projections) ^
                    "/" ^ Int.toString numeric ^
                    "/" ^ Int.toString bounded ^
                    "/" ^ Int.toString closed ^
                    "/" ^ Int.toString reducible ^
                    "/" ^ Int.toString index_nodes ^
                    " word-mul-widths=" ^
                    String.concatWith ","
                      (List.map Arbnum.toString mul_widths) ^
                    " word-mul-operands=" ^
                    String.concatWith "," mul_operands ^
                    " heads=" ^ class_text ^
                  " word-bit=" ^ word_bit_text ^
                  " variable-bit=" ^ variable_bit_text
                end
              else ""
          in
            Feedback.HOL_MESG
              ("CPC FP circuit: definitions=" ^
               Int.toString (List.length definitions) ^
               " leaves=" ^ Int.toString leaf_count ^
               " elapsed=" ^
               Real.toString
                 (Time.toReal
                   (Time.- (Time.now (), circuit_started))) ^
               add_summary);
            TextIO.flushOut TextIO.stdOut
          end
        else ()
      (* Negative hints only: evaluate the producer's SMALL Boolean gate
         program, never its realized operands. A model can reject a candidate;
         it cannot publish a theorem. Every accepted candidate still runs the
         unchanged checked SAT prover below. This avoids asking HolSat to
         construct/report a large model for an obviously wrong FP binding. *)
      fun has_counterexample () =
        let
          val variables = List.map #redex (!substitutions)
          val ids = List.foldl (fn (variable,(next,table)) =>
            (next+1,Redblackmap.insert
              (table,#1 (Term.dest_var variable),next)))
            (0,Redblackmap.mkDict String.compare) variables
          val values = Array.array (#1 ids,false)
          fun index variable = Redblackmap.find
            (#2 ids,#1 (Term.dest_var variable))
          fun compile term =
            if Term.is_var term then
              let val id = index term in fn () => Array.sub (values,id) end
            else if Term.is_const term then
              if Term.same_const term boolSyntax.T then (fn () => true)
              else if Term.same_const term boolSyntax.F then (fn () => false)
              else raise ERR "trust" "unexpected circuit model constant"
            else if boolSyntax.is_neg term then
              let val operand = compile (boolSyntax.dest_neg term) in
                fn () => not (operand ()) end
            else if boolSyntax.is_cond term then
              let
                val (test,yes,no) = boolSyntax.dest_cond term
                val test = compile test
                val yes = compile yes
                val no = compile no
              in fn () => if test () then yes () else no () end
            else
              let
                val (left,right,operation) =
                  if boolSyntax.is_conj term then
                    let val (a,b) = boolSyntax.dest_conj term in
                      (a,b,fn (a,b) => a andalso b) end
                  else if boolSyntax.is_disj term then
                    let val (a,b) = boolSyntax.dest_disj term in
                      (a,b,fn (a,b) => a orelse b) end
                  else if boolSyntax.is_imp term then
                    let val (a,b) = boolSyntax.dest_imp term in
                      (a,b,fn (a,b) => not a orelse b) end
                  else if boolSyntax.is_eq term then
                    let val (a,b) = boolSyntax.dest_eq term in
                      (a,b,fn (a,b) => a = b) end
                  else raise ERR "trust" "unexpected circuit model gate"
                val left = compile left
                val right = compile right
              in fn () => operation (left (),right ()) end
          val program = List.map (fn (_,definition,_) =>
            let
              val (variable,body) = boolSyntax.dest_eq definition
              val id = index variable
              val evaluate = compile body
            in fn () => Array.update (values,id,evaluate ()) end) definitions
          val output = compile root
          val inputs = Array.foldl
            (fn (bucket,rest) => List.map (index o #2) bucket @ rest)
            [] leaves
          val samples = List.take (inputs,Int.min
            (List.length inputs,max_cached_theorem_dag_nodes))
          fun evaluate () =
            (List.app (fn gate => gate ()) program;not (output ()))
          fun check initial selected =
            (Array.modify (fn _ => initial) values;
             List.app (fn id => Array.update (values,id,not initial)) selected;
             evaluate ())
          (* Fixed-seed hints are deterministic, not a solver or proof rule.
             Mixed exponent/significand bindings need more than one-hot tests. *)
          val seed = ref (0wx43504331 : Word32.word)
          fun bit () =
            (seed := Word32.+
               (Word32.* (!seed,0w1664525),0w1013904223);
             Word32.>= (!seed,0wx80000000))
          fun mixed 0 = false
            | mixed remaining =
                (Array.modify (fn _ => false) values;
                 List.app (fn id => Array.update (values,id,bit ())) inputs;
                 evaluate () orelse mixed (remaining-1))
        in
          check false [] orelse check true [] orelse
          List.exists (fn id => check false [id]) samples orelse
          List.exists (fn id => check true [id]) samples orelse
          mixed max_cached_theorem_dag_nodes
        end
      val law = SmtResource.with_resource_step_time
        (if large_circuit then "BitVector" else "Skeleton")
        "cpc-trust-fp-atom-circuit-sat"
        (fn () =>
          if has_counterexample () then
            (circuit_trace "negative countermodel hint";
             on_model NONE)
          else if List.null definitions then
            (case Library.capture_sat HolSatLib.SAT_PROVE_ONLY template of
               Library.Sat_proved theorem => theorem
             | Library.Sat_counterexample witness => on_model witness)
          else
            SmtCircuitSat.prove_cnf_on_model on_model (cnf_body, root)) ()
        handle Feedback.HOL_ERR holerr =>
          (if cpc_trace_on () then
             (Feedback.HOL_MESG
               ("CPC FP circuit SAT declined: " ^
                SmtResource.bounded_text 200
                  (Feedback.message_of holerr));
              TextIO.flushOut TextIO.stdOut)
           else ();
           raise Feedback.HOL_ERR holerr)
      val _ = if cpc_trace_on () then
          (Feedback.HOL_MESG
            ("CPC FP circuit SAT elapsed=" ^
             Real.toString
               (Time.toReal
                 (Time.- (Time.now (), circuit_started))));
           TextIO.flushOut TextIO.stdOut)
        else ()
      val theorem = SmtResource.with_resource_step_time
        "BitVector" "cpc-fp-circuit-instantiation"
        (fn () =>
          let
            (* Compose the two schematic laws before substituting the
               realized gates, which can be much larger than the CNF. *)
            val law = if List.null definitions then law
              else
                let
                  val antecedent = boolSyntax.lhs (Thm.concl cnf_equivalence)
                  val cnf = Thm.EQ_MP cnf_equivalence (Thm.ASSUME antecedent)
                in Thm.DISCH antecedent (Thm.MP law cnf) end
          in observed_inst (!substitutions) law end) ()
      val _ = circuit_trace "SAT instantiated"
      val alignment_memo = Array.array
        (boolean_dag_bucket_count,
         [] : (Term.term * Term.term * Thm.thm) list)
      (* These are producer CNF constructors, not arbitrary semantic keys.
         A bounded deeper hint separates clauses without hashing their opaque
         substituted operands. Never open a binder for a cache hint. *)
      val alignment_hint = boolean_dag_opaque_hash
      fun alignment_index left right =
        (alignment_hint 7 left * 67 + alignment_hint 7 right) mod
        boolean_dag_bucket_count
      fun alignment_peek left right =
        case List.find (fn (saved_left, saved_right, _) =>
            Portable.pointer_eq (saved_left, left) andalso
            Portable.pointer_eq (saved_right, right))
            (Array.sub
              (alignment_memo, alignment_index left right)) of
          SOME (_, _, theorem) => SOME theorem
        | NONE => NONE
      fun alignment_insert left right theorem =
        let val index = alignment_index left right in
          Array.update
            (alignment_memo, index,
             (left, right, theorem) ::
               Array.sub (alignment_memo, index))
        end
      fun align left right =
        if Portable.pointer_eq (left,right) then
          (ignore (#full_type circuit_admission (Term.type_of left));
           Thm.REFL left)
        else case alignment_peek left right of
          SOME proof => proof
        | NONE =>
            let
              val _ = ignore (#full_type circuit_admission (Term.type_of left))
              val _ = ignore (#full_type circuit_admission (Term.type_of right))
              val proof =
                case source_equality left right of
                  SOME proof => proof
                | NONE => if Term.is_comb left andalso Term.is_comb right then
                  let
                    val lifted = Thm.MK_COMB
                      (align (Term.rator left) (Term.rator right),
                       align (Term.rand left) (Term.rand right))
                  in
                    (* Exact child pointers bound each native comparison to
                       this constructor, not the realized operand DAG. *)
                    Thm.TRANS (Thm.TRANS (Thm.REFL left) lifted)
                      (Thm.REFL right)
                  end
                else if Term.is_abs left orelse Term.is_abs right then
                  SmtSkeletonProve.nodewise_equality left right
                else if shared_aconv left right then Thm.ALPHA left right
                else raise ERR "trust"
                  "FP atom circuit definition endpoints differ"
              val _ = alignment_insert left right proof
            in proof end
      val result = SmtResource.with_resource_step_time
        "BitVector" "cpc-fp-circuit-reconstruct"
        (fn () => if List.null definitions then theorem
        else
          let
            val (antecedent, _) = boolSyntax.dest_imp (Thm.concl theorem)
            fun prove_definition
                ((_, _, proof), instantiated_definition) =
              let
                val (left,right) =
                  boolSyntax.dest_eq instantiated_definition
                val base = case proof of
                    SOME theorem =>
                      let val source = boolSyntax.lhs (Thm.concl theorem) in
                        Thm.TRANS (align left source) theorem
                      end
                  | NONE => Thm.REFL left
                val endpoint = boolSyntax.rhs (Thm.concl base)
                val exact = Thm.TRANS base (align endpoint right)
              in
                Thm.EQ_MP (Thm.REFL instantiated_definition) exact
              end
            fun prove_tree term remaining =
              if boolSyntax.is_conj term then
                let
                  val (left, right) = boolSyntax.dest_conj term
                  val (left_proof, after_left) =
                    prove_tree left remaining
                  val (right_proof, after_right) =
                    prove_tree right after_left
                in
                  (Thm.EQ_MP (Thm.REFL term)
                     (Thm.CONJ left_proof right_proof),
                   after_right)
                end
              else
                case remaining of
                  definition :: rest =>
                    (prove_definition (definition, term), rest)
                | [] => raise ERR "trust"
                    "FP atom circuit definition tree is too short"
            val (definition_theorem, remaining) =
              prove_tree antecedent definitions
            val _ = List.null remaining orelse raise ERR "trust"
              "FP atom circuit definition tree is too long"
            val _ = circuit_trace "definitions proved"
          in Thm.MP theorem definition_theorem end) ()
    in result
    end
  val prove_boolean_circuit_tautology_stopping =
    prove_boolean_circuit_tautology_using Library.sat_counterexample

  val prove_boolean_circuit_tautology =
    prove_boolean_circuit_tautology_stopping []

  (* Try PROVER; if it declines or fails, run CONTINUATION.  Interrupt and
     timeouts propagate. *)
  fun next_fp prover continuation =
    prover () handle SmtFpGraph.Declined _ => continuation ()
                   | Feedback.HOL_ERR _ => continuation ()

  exception FpBindingCounterexample
  fun bounded_fp_word_circuit replay =
    replay SmtWordGraph.normalize_retaining_sources_with_node_conversion ()

  fun steering_fp_word_circuit replay =
    replay SmtWordGraph.normalize_retaining_sources_with_steering_import ()

  (* Treat unchanged normalization as a decline of the retained retry. *)
  fun retry_fp_word_circuit replay =
    steering_fp_word_circuit replay
    handle Conv.UNCHANGED =>
             raise ERR "trust" "FP word circuit made no progress"

  (* Stop at FP inputs and never treat a bound variable inside an
     operand's definition as an independent input to the circuit. *)
  fun fp_bridge_sources target =
    let
      val sources = ref ([] : Term.term list)
      val seen = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 7, plateau = 4093}
      fun collect term =
        case SmtPointerTable.probe seen term of
          SmtPointerTable.Bound () => ()
        | SmtPointerTable.Unbound place =>
            (if SmtFpGraph.is_fp_input term then
               if List.exists (Term.aconv term) (!sources) then ()
               else sources := term :: !sources
             else if Term.is_comb term then
               (collect (Term.rator term); collect (Term.rand term))
             else ();
             SmtPointerTable.settle seen place term ())
      val _ = collect target
    in !sources end

  (* A theory lemma may express congruence as an implication, with
     redundant equalities among the conjuncts. Prove it at its scope,
     before any enclosing assumption is discharged. *)
  fun implication_congruence target =
    let
      val (guard, conclusion) = boolSyntax.dest_imp target
      val (left, right) = boolSyntax.dest_eq conclusion
      val (f, xs) = boolSyntax.strip_comb left
      val (g, ys) = boolSyntax.strip_comb right
      val _ = List.length xs = List.length ys orelse
        raise ERR "implication_congruence" "different arities"
      val premises = List.filter (boolSyntax.is_eq o Thm.concl)
        (Drule.CONJUNCTS (Thm.ASSUME guard))
      val edges = premises @ List.map Thm.SYM premises
      (* Follow equalities in either orientation, carrying a kernel proof
         from the original argument to each reachable endpoint. *)
      fun equality (x, y) =
        let
          fun visit [] _ = raise ERR "implication_congruence"
                "operand equality absent"
            | visit (proof :: pending) unused =
                let val here = boolSyntax.rhs (Thm.concl proof) in
                  if Term.aconv here y then proof
                  else
                    let
                      val (outgoing, rest) = List.partition
                        (Term.aconv here o boolSyntax.lhs o Thm.concl) unused
                      val next = List.map (fn th => Thm.TRANS proof th)
                        outgoing
                    in visit (next @ pending) rest end
                end
        in visit [Thm.REFL x] edges end
      val result = ListPair.foldlEq
        (fn (x, y, th) => Thm.MK_COMB (th, equality (x, y)))
        (equality (f, g)) (xs, ys)
    in Thm.DISCH guard result end

  val rounding_type =
    Type.mk_thy_type {Thy = "smtfloat", Tyop = "smt_rounding", Args = []}
  fun is_rounding_type ty = ty = rounding_type

  (* A CPC rounding comparison may use the concrete code for either
     constructor. Evaluate only such codes, leaving symbolic modes opaque. *)
  fun rounding_comparison target =
    let
      val (m, n) = boolSyntax.dest_eq (boolSyntax.lhs target)
      val law = Drule.SPECL [m, n]
        smtfloatReplayWordTheory.smtfp_cvc_rounding_compare
      fun code term =
        if Term.is_const (Term.rand term) then bossLib.EVAL term
        else Thm.REFL term
      val codes = Conv.RAND_CONV (Conv.RAND_CONV
        (Conv.THENC (Conv.LAND_CONV code, Conv.RAND_CONV code)))
    in
      if Term.aconv target (Thm.concl law) then law
      else SmtSkeletonProve.exact_conclusion target (Conv.CONV_RULE codes law)
    end

  fun replay_trust_admitted_mode_using word_circuit bag_sources
      candidate_validation
      admit allow_defer force_fp state prems target =
    SmtSeqProve.with_admission_errors (fn () =>
    let
      val _ = Term.type_of target = Type.bool orelse
        raise ERR "trust" "expected a Boolean target"
      val exact = SmtSkeletonProve.exact_conclusion target
      fun checked prover () = exact (prover ())
      fun checked_next_fp prover continuation =
        next_fp (checked prover) continuation
      fun checked_rung rung budget = Option.map exact (rung budget)
      fun context_terms () =
        HOLset.listItems (#asserted_hyps state) @ scoped_hypotheses state @
        List.map Thm.concl prems
      fun discharge_prems thm =
        List.foldl (fn (premise, proved) => Drule.PROVE_HYP premise proved)
          thm prems
      fun prove_scoped_arithmetic () =
        discharge_prems (Tactical.TAC_PROOF ((context_terms (), target),
          Tactical.THEN
            (Tactical.REPEAT Tactic.COND_CASES_TAC,
             Tactical.THEN
               (bossLib.FULL_SIMP_TAC (bossLib.srw_ss()) [],
                intLib.ARITH_TAC))))
      fun replay_rdiv () =
        let
          val (left, right) = boolSyntax.dest_eq target
          val (f, operands) = boolSyntax.strip_comb left
          val smt_rdiv = Term.prim_mk_const
            {Thy = "HolSmt", Name = "smt_rdiv"}
          val (numerator, denominator) =
            case operands of [x, y] => (x, y)
            | _ => raise ERR "trust" "expected binary smt_rdiv term"
          val _ = Term.same_const f smt_rdiv orelse
            raise ERR "trust" "unsupported trusted operator"
          fun valid_nonzero_rewrite () =
            let
              val nonzero = Tactical.TAC_PROOF
                (([], boolSyntax.mk_neg
                    (boolSyntax.mk_eq (denominator, realSyntax.zero_tm))),
                 bossLib.SIMP_TAC (bossLib.srw_ss()) [])
              val to_div = Thm.MP
                (Drule.SPECL [numerator, denominator]
                  HolSmtTheory.smt_rdiv_eq_div) nonzero
              val div_to_right = Tactical.TAC_PROOF
                (([], boolSyntax.mk_eq
                    (realSyntax.mk_div (numerator, denominator), right)),
                 bossLib.SIMP_TAC (bossLib.srw_ss()) [realTheory.real_div])
            in
              Thm.TRANS to_div div_to_right
            end
          fun irrelevant_zero_rewrite () =
            let
              val _ = Term.aconv right
                (realSyntax.mk_div (numerator, denominator)) orelse
                raise ERR "trust" "trusted rewrite is not rdiv-to-division"
              val _ = Tactical.TAC_PROOF
                (([], boolSyntax.mk_eq (denominator, realSyntax.zero_tm)),
                 bossLib.SIMP_TAC (bossLib.srw_ss()) [])
            in
              Thm.REFL left
            end
        in
          profile "CPC(rung:trust/rdiv_nonzero)" valid_nonzero_rewrite ()
          handle Feedback.HOL_ERR _ =>
            profile "CPC(rung:trust/rdiv_zero_irrelevant)"
              irrelevant_zero_rewrite ()
        end
      fun replay_set_direct budget =
        let
          val context =
            HOLset.listItems (#asserted_hyps state) @ scoped_hypotheses state @
            List.map Thm.concl prems
          fun card_lower_bound () =
            let
              val (injected_card, lower) = intSyntax.dest_geq target
              val number = intSyntax.dest_injected injected_card
              val set = pred_setSyntax.dest_card number
            in
              if Term.aconv lower intSyntax.zero_tm then
                let
                  val n = Term.genvar numSyntax.num
                  val proof = Tactical.TAC_PROOF
                    (([], intSyntax.mk_geq
                       (Term.mk_comb (intSyntax.int_injection, n), lower)),
                     intLib.ARITH_TAC)
                in Thm.INST [{redex = n, residue = number}] proof end
              else
                let
                  val _ = Term.aconv lower intSyntax.one_tm orelse
                    raise ERR "trust" "expected cardinality lower bound one"
                  fun member_of_set tm =
                    case Lib.total pred_setSyntax.dest_in tm of
                      SOME (_, member_set) => Term.aconv member_set set
                    | NONE => false
                  val membership =
                    case List.find member_of_set context of
                      SOME tm => tm
                    | NONE => raise ERR "trust" "missing Set membership premise"
                  val (element, _) = pred_setSyntax.dest_in membership
                  val finite = Tactical.TAC_PROOF
                    ((context, pred_setSyntax.mk_finite set),
                     bossLib.ASM_SIMP_TAC (bossLib.srw_ss ()) [])
                  val s = Term.genvar (Term.type_of set)
                  val x = Term.genvar (Term.type_of element)
                  val member = pred_setSyntax.mk_in (x, s)
                  val nonzero = boolSyntax.mk_neg
                    (boolSyntax.mk_eq
                      (pred_setSyntax.mk_card s, numSyntax.zero_tm))
                  val nonzero_proof = Tactical.TAC_PROOF
                    (([member, pred_setSyntax.mk_finite s], nonzero),
                     bossLib.METIS_TAC
                       [pred_setTheory.CARD_EQ_0,
                        pred_setTheory.MEMBER_NOT_EMPTY])
                  val positive = Tactical.TAC_PROOF
                    (([nonzero], intSyntax.mk_geq
                       (Term.mk_comb (intSyntax.int_injection,
                          pred_setSyntax.mk_card s), intSyntax.one_tm)),
                     intLib.ARITH_TAC)
                  val instantiated = Thm.INST [{redex = s, residue = set},
                       {redex = x, residue = element}]
                    (Drule.PROVE_HYP nonzero_proof positive)
                in
                  Drule.PROVE_HYP finite instantiated
                end
            end
          fun contextual () =
            SmtResource.or_else
              (fn () =>
                Tactical.TAC_PROOF ((context, target),
                  bossLib.ASM_SIMP_TAC (bossLib.srw_ss ()) []))
              card_lower_bound
          val limit = SmtResource.max_bitblast_term_nodes
          fun budgeted () =
            if List.exists (fn term =>
                SmtResource.term_nodes_up_to limit term > limit)
                (target :: context) then NONE
            else SOME (contextual ())
          fun resumed () =
            if List.exists (fn premise => Term.aconv premise target) context
            then Thm.ASSUME target
            else contextual ()
          val proof =
            case budget of
              SmtResource.Unbudgeted => SOME (resumed ())
            | SmtResource.Budgeted =>
                Option.join (SmtResource.try_resource_step_time
                  "Set" "contextual" budgeted ())
        in
          Option.map (fn thm =>
            List.foldl (fn (premise, proved) => Drule.PROVE_HYP premise proved)
              thm prems) proof
        end
      fun replay_set () =
        SmtResource.budget_ladder (checked_rung replay_set_direct)
          [checked_rung (SmtArrayProve.array_rung target)]
      fun replay_bag budget =
        SmtBagProve.bag_rung SmtStepProve.prove_multiplicities target budget
      fun prove_scoped_bag budget =
        let
          (* Source hypotheses are the premises of the final closure. *)
          val rung = case bag_sources of
            SOME (sources, use_combination) =>
              SmtBagProve.bag_contextual_rung_using use_combination
                SmtStepProve.prove_multiplicities (HOLset.listItems sources)
          | NONE => SmtBagProve.bag_contextual_rung
                      SmtStepProve.prove_multiplicities (context_terms ())
        in
          Option.map discharge_prems (rung target budget)
        end
      val fp_lowering = Portable.HOLSusp.delay SmtFpGraph.new_lowering
      fun replay_fp () =
        SmtFpProve.fp_prove_with_atom_lowering
          (SmtFpGraph.lower_atom_in (Portable.HOLSusp.force fp_lowering))
          arith_prove [] target
      fun replay_fp_word_bridge () =
        let
          val sources = fp_bridge_sources target
          val variables = List.map (Term.genvar o Term.type_of) sources
          val pairs = ListPair.zip (sources, variables)
          val memo = ref
            (Redblackmap.mkDict Term.compare :
              (Term.term, Term.term) Redblackmap.dict)
          fun abstract term =
            case Redblackmap.peek (!memo, term) of
              SOME result => result
            | NONE =>
                let
                  val result =
                    case List.find (fn (source, _) => Term.aconv source term)
                        pairs of
                      SOME (_, variable) => variable
                    | NONE =>
                        if Term.is_comb term then
                          Term.mk_comb
                            (abstract (Term.rator term),
                             abstract (Term.rand term))
                        else term
                  val _ = memo := Redblackmap.insert (!memo, term, result)
                in result end
          val schematic_target = abstract target
          val (left, right) = boolSyntax.dest_eq schematic_target
          fun fp_value_equality term =
            boolSyntax.is_eq term andalso
            let val (first, second) = boolSyntax.dest_eq term in
              Term.type_of first <> Type.bool andalso
              Term.type_of first = Term.type_of second andalso
              SmtFpGraph.lower_atom_domain term
            end
          val _ = Term.type_of left = Type.bool andalso
              (fp_value_equality left orelse fp_value_equality right) orelse
            raise ERR "trust"
              "not a Boolean bridge for floating-point value equality"
          val schematic_proof =
          (fn target =>
            let
              val (left, right) = boolSyntax.dest_eq target
              val left_theorem = SmtFpGraph.convert_atom left
              val equality_head = Term.rator (Term.rator target)
              val converted = Thm.MK_COMB
                (Thm.MK_COMB (Thm.REFL equality_head, left_theorem),
                 Thm.REFL right)
              val converted_residue =
                boolSyntax.rhs (Thm.concl converted)
              val bit_leaf_ss = simpLib.++
                (simpLib.empty_ss, fcpLib.FCP_ss)
              val arithmetic_leaf_ss = simpLib.++
                (bossLib.srw_ss(), wordsLib.WORD_BIT_EQ_ss)
              fun bridge_node_conversion term =
                (SmtFpGraph.convert_word_projection term
                 handle Conv.UNCHANGED =>
                   let
                     val (head, _) = boolSyntax.strip_comb term
                     val _ = Term.is_const head orelse raise Conv.UNCHANGED
                     val {Thy, ...} = Term.dest_thy_const head
                   in
                     if Thy = "fcp" then
                       let
                         val (_, arguments) = boolSyntax.strip_comb term
                         val indexed = List.hd arguments
                         val (indexed_head, _) =
                           boolSyntax.strip_comb indexed
                         val {Thy = indexed_theory,
                              Name = indexed_name, ...} =
                           Term.dest_thy_const indexed_head
                       in
                         if indexed_theory = "words" andalso
                            indexed_name = "word_compare" then
                           Conv.REWR_CONV
                             smtfloatReplayRoundingTheory.word_compare_index
                             term
                         else raise Conv.UNCHANGED
                       end
                     else if List.exists (fn name => Thy = name)
                         ["bit", "prim_rec", "arithmetic"] then
                       simpLib.SIMP_CONV arithmetic_leaf_ss [] term
                     else raise Conv.UNCHANGED
                   end)
                handle Empty => raise Conv.UNCHANGED
              fun normalize_words 0 current = current
                | normalize_words remaining current =
                    let
                      val residue = boolSyntax.rhs (Thm.concl current)
                      val next = SmtResource.with_bitblast_step_time
                        "cpc-trust-fp-word-normalize"
                        (SmtWordGraph.normalize_with_node_conversion
                          bridge_node_conversion) residue
                    in normalize_words (remaining - 1)
                      (Thm.TRANS current next) end
                    handle Conv.UNCHANGED => current
              val word_theorem =
                normalize_words 8 (Thm.REFL converted_residue)
              val normalized = Thm.TRANS converted word_theorem
              val residue = boolSyntax.rhs (Thm.concl normalized)
              (* The compact bridge input was admitted by SmtWordGraph.
                 Its checked conversion may generate a larger but shared
                 Boolean output, just as ordinary skeleton atom expansion
                 may; do not reclassify that generated graph as a fresh
                 untrusted input. *)
              fun leaf_theory atom =
                let val (head, _) = boolSyntax.strip_comb atom in
                  if Term.is_const head then
                    SOME (#Thy (Term.dest_thy_const head))
                  else NONE
                end
              fun fcp_conversion atom =
                let
                  val (_, arguments) = boolSyntax.strip_comb atom
                  val indexed = List.hd arguments
                  val (head, _) = boolSyntax.strip_comb indexed
                  val {Thy, Name, ...} = Term.dest_thy_const head
                in
                  if Thy = "words" andalso Name = "word_compare" then
                    Conv.REWR_CONV
                      smtfloatReplayRoundingTheory.word_compare_index atom
                  else if Thy = "words" andalso Name = "n2w" then
                    Conv.REWR_CONV wordsTheory.word_index_n2w atom
                  else if Thy = "bool" andalso Name = "COND" then
                    simpLib.SIMP_CONV bit_leaf_ss
                      [boolTheory.COND_RAND] atom
                  else raise Conv.UNCHANGED
                end
                handle Empty => raise Conv.UNCHANGED
              fun primitive_leaf_conversion atom =
                let
                  fun attempt () =
                    case leaf_theory atom of
                      SOME "fcp" => SOME (fcp_conversion atom)
                    | SOME theory =>
                        if List.exists (fn name => theory = name)
                            ["bit", "prim_rec", "arithmetic"] then
                          SOME
                            (simpLib.SIMP_CONV arithmetic_leaf_ss [] atom)
                        else NONE
                    | NONE => NONE
                in
                  attempt ()
                  handle Conv.UNCHANGED => NONE
                       | Feedback.HOL_ERR _ => NONE
                end
              val leaf_proofs = ref (Redblackmap.mkDict Term.compare)
              val owners = ref (Redblackmap.mkDict Term.compare)
              val seen = ref (HOLset.empty Term.compare)
              fun collect term =
                if HOLset.member (!seen, term) then ()
                else
                  (seen := HOLset.add (!seen, term);
                   case SmtSkeletonProve.skeleton_children term of
                     SOME children => List.app collect children
                   | NONE =>
                       (case primitive_leaf_conversion term of
                          SOME theorem =>
                            (leaf_proofs := Redblackmap.insert
                               (!leaf_proofs, term, theorem);
                             owners := Redblackmap.insert
                               (!owners, term, "leaf-normalization"))
                        | NONE => ()))
              val _ = collect residue
              fun expand_leaf atom =
                case Redblackmap.peek (!leaf_proofs, atom) of
                  SOME theorem => SmtSkeletonProve.Expanded theorem
                | NONE => SmtSkeletonProve.Unable
              val measure = SmtResource.term_measure residue
              val context = SmtSkeletonProve.new_context
                [{name = "leaf-normalization", expand = expand_leaf}]
              val {theorem = proof, ...} =
                SmtResource.with_bitblast_step_time
                  "cpc-trust-fp-word-circuit"
                  (fn () => SmtSkeletonProve.prove_with_owners
                    context (!owners) measure residue) ()
            in
              Thm.EQ_MP (Thm.SYM normalized) proof
            end) schematic_target
          val substitutions = ListPair.mapEq
            (fn (source, variable) =>
              {redex = variable, residue = source})
            (sources, variables)
        in observed_inst substitutions schematic_proof end
        handle Conv.UNCHANGED =>
          raise ERR "trust" "FP/word bridge made no progress"
      fun replay_fp_word_circuit retained () =
        let
          fun fp_source term =
            let val {Thy, Tyop, ...} =
              Type.dest_thy_type (Term.type_of term)
            in
              Thy = "smtfloat" andalso Tyop = "smtfp"
            end
            handle Feedback.HOL_ERR _ => false
          val seen = Array.array
            (boolean_dag_bucket_count,[] : Term.term list)
          val bucket = SmtReplayImport.pointer_bucket
            4 boolean_dag_bucket_count
          val sources = ref ([] : Term.term list)
          fun collect term =
            let val index = bucket term in
              if List.exists (fn saved => Portable.pointer_eq (saved,term))
                  (Array.sub (seen,index)) then ()
              else
                (Array.update (seen,index,term::Array.sub (seen,index));
                 if fp_source term then sources := term :: !sources
                 else List.app collect (SmtResource.term_children term))
            end
          val _ = collect target
          (* Keep the actual operands through both word and Boolean passes.
             Abstracting the whole word circuit and INSTing it afterward
             unfolds the shared program; normalizing an unprotected field
             projection also descends into the source's choice body. *)
          val pairs = List.map (fn source =>
            (source,if Term.is_var source then source
                    else Term.genvar (Term.type_of source))) (!sources)
          val substitutions = List.mapPartial (fn (source,variable) =>
            if Portable.pointer_eq (source,variable) then NONE
            else SOME {redex=variable,residue=source}) pairs
          fun abstract term =
            case List.find (fn (source,_) =>
                Portable.pointer_eq (source,term)) pairs of
              SOME (_,variable) => variable
            | NONE => if Term.is_comb term then
                let
                  val (operator,operand) = Term.dest_comb term
                  val left = abstract operator
                  val right = abstract operand
                in if Portable.pointer_eq (operator,left) andalso
                      Portable.pointer_eq (operand,right) then term
                   else Term.mk_comb (left,right) end
              else term
          fun convert_node term =
            SmtFpGraph.convert_word_projection term
            handle Conv.UNCHANGED =>
              if not (SmtFpGraph.lower_atom_domain term) then
                raise Conv.UNCHANGED
              else
                let
                  (* A canonical field constraint is parametric in the
                     entire FP value, including an arithmetic result. Lower
                     flags with that value opaque, not its add/sub circuit. *)
                  val schema = abstract term
                  val law = SmtFpGraph.convert_atom schema
                  val _ = SmtResource.check_nodes "trust"
                    SmtResource.term_nodes_up_to
                    SmtResource.max_bv_replay_term_nodes (Thm.concl law)
                in SmtSkeletonProve.anchor_left term
                  (if Portable.pointer_eq (schema,term) then law
                   else observed_inst substitutions law) end
          val normalized = normalize_fp_word_data_using retained (!sources)
            convert_node target
          val residue = boolSyntax.rhs (Thm.concl normalized)
          fun canonical_fact source =
            let
              val variable = Term.genvar (Term.type_of source)
              val base = Drule.ISPECL [variable]
                (Drule.GEN_ALL
                  smtfloatReplayRoundingTheory.smtfp_rep_canonical_fields)
              val formula = Thm.concl base
              val beta = Conv.TOP_DEPTH_CONV
                (Conv.FIRST_CONV
                  [Conv.REWR_CONV boolTheory.LET_THM,Thm.BETA_CONV]) formula
                handle Conv.UNCHANGED => Thm.REFL formula
              (* Only this bounded field law, before circuit realization,
                 receives the actual source. No beta descent visits it. *)
            in observed_inst [{redex=variable,residue=source}]
              (Thm.EQ_MP beta base) end
          val facts = List.map canonical_fact (!sources)
          val implication = List.foldr boolSyntax.mk_imp residue
            (List.map Thm.concl facts)
          val circuit_proof = prove_boolean_circuit_tautology_stopping
            (!sources) implication
          val proof = List.foldl
            (fn (fact, theorem) => Thm.MP theorem fact)
            circuit_proof facts
        in SmtSkeletonProve.exact_conclusion target
          (Thm.EQ_MP (Thm.SYM normalized) proof) end
      fun replay_fp_atom_bridge_uncached () =
            let
              val bridge_started = Time.now ()
              fun stage_message stage = "CPC FP bridge: " ^ stage ^
                " elapsed=" ^ Time.toString
                  (Time.- (Time.now (),bridge_started))
              fun trace_start stage =
                if cpc_trace_on () then
                  (Feedback.HOL_MESG (stage_message stage);
                   TextIO.flushOut TextIO.stdOut)
                else ()
              val _ = trace_start "source collection begin"
              fun source_value term =
                SmtFpGraph.is_fp_input term orelse
                (is_rounding_type (Term.type_of term) andalso
                 (Term.is_var term orelse boolSyntax.is_select term orelse
                  boolSyntax.is_cond term))
              val source_admission =
                SmtSkeletonProve.new_type_admission_context ()
              val check_source = source_checks ()
              fun native_source source = check_source source (fn () =>
                Option.isSome (#raw_size source_admission
                  (fp_source_limit source) source) andalso
                (#admit_abstraction source_admission
                  "cpc-fp-source-identity" source; true))
              fun source_equal left right =
                Portable.pointer_eq (left,right) orelse
                (#type_id source_admission (Term.type_of left) =
                 #type_id source_admission (Term.type_of right) andalso
                 native_source left andalso native_source right andalso
                 Term.aconv left right)
              val source_seen = Array.array
                (boolean_dag_bucket_count,[] : Term.term list)
              val pointer_bucket = SmtReplayImport.pointer_bucket
                4 boolean_dag_bucket_count
              val sources = ref ([] : Term.term list)
              val source_occurrences = ref ([] : Term.term list)
              fun collect_sources term =
                if List.exists (fn saved => Portable.pointer_eq (saved,term))
                    (Array.sub (source_seen,pointer_bucket term)) then ()
                else
                  (let val index = pointer_bucket term in
                     Array.update (source_seen,index,
                       term::Array.sub (source_seen,index))
                   end;
                   if source_value term then
                     (source_occurrences := term :: !source_occurrences;
                      if List.exists (fn saved =>
                          Portable.pointer_eq (saved,term)) (!sources) orelse
                         List.exists (fn saved => source_equal saved term)
                           (!sources) then ()
                      else sources := term :: !sources)
                   else List.app collect_sources
                     (SmtResource.term_children term))
              (* Candidate bindings can put a different FP source only in
                 the encoded word side. It too must be an opaque parameter:
                 otherwise native alias searches and word normalization keep
                 revisiting its large, unrelated Skolem body. *)
              val _ = collect_sources target
              val _ = trace_start "source collection complete"
              (* The bridge is parametric in FP operands.  Schematic
                 sources keep a large Hilbert-choice/Skolem operand opaque
                 while its checked canonical-field law is proved once for
                 a variable and then instantiated by the kernel. *)
              val abstract_large =
                SmtResource.dag_nodes_up_to
                  (max_cached_theorem_dag_nodes + 1) target >
                  max_cached_theorem_dag_nodes orelse
                (let val (left, _) = boolSyntax.dest_eq target
                 in Term.type_of left <> Type.bool end
                 handle Feedback.HOL_ERR _ => false)
              fun trace_bridge stage =
                if abstract_large andalso
                   cpc_trace_on () then
                  (Feedback.HOL_MESG (stage_message stage);
                   TextIO.flushOut TextIO.stdOut)
                else ()
              val _ = trace_bridge
                ("sources=" ^ Int.toString (List.length (!sources)))
              (* Source variables are already opaque parameters. Renaming
                 them back after realization would make native INST unfold
                 the shared circuit, even for a mere variable renaming. *)
              val source_variables = List.map
                (fn source => if Term.is_var source orelse
                     not abstract_large then source
                   else Term.genvar (Term.type_of source)) (!sources)
              val source_pairs = ListPair.zip (!sources, source_variables)
              (* The source may be a large choice term occurring inside many
                 circuit nodes.  A shallow, alpha-invariant fingerprint
                 avoids repeatedly alpha-comparing it with unrelated nodes;
                 equal fingerprints are only a prefilter, never a proof of
                 equality. *)
              fun source_hash _ term = pointer_bucket term
              val source_fingerprints = List.map
                (fn (source, variable) =>
                  (source, variable, source_hash 5 source)) source_pairs
              fun source_replacement term =
                (* Even alpha-equal variable occurrences keep their actual
                   pointers. They need no abstraction or final renaming. *)
                if Term.is_var term then NONE
                else if abstract_large then
                  case List.find (fn (source,_,_) =>
                      Portable.pointer_eq (source,term)) source_fingerprints of
                    SOME (_,variable,_) => SOME variable
                  | NONE =>
                      let val fingerprint = source_hash 5 term in
                        Option.map (fn (_,variable,_) => variable)
                          (List.find (fn (source,_,saved) =>
                            fingerprint = saved andalso
                            source_equal source term) source_fingerprints)
                      end
                else NONE
              val abstraction_memo = Array.array
                (boolean_dag_bucket_count,[] : (Term.term * Term.term) list)
              fun abstraction_peek term = Option.map #2 (List.find
                (fn (saved,_) => Portable.pointer_eq (saved,term))
                (Array.sub (abstraction_memo,pointer_bucket term)))
              fun abstract_sources term =
                case abstraction_peek term of
                  SOME result => result
                | NONE =>
                    let
                      val result =
                        case source_replacement term of
                          SOME variable => variable
                        | NONE =>
                            if Term.is_comb term then
                              let
                                val operator = Term.rator term
                                val operand = Term.rand term
                                val new_operator = abstract_sources operator
                                val new_operand = abstract_sources operand
                              in
                                if Portable.pointer_eq
                                     (operator,new_operator) andalso
                                   Portable.pointer_eq (operand,new_operand)
                                then term
                                else Term.mk_comb (new_operator,new_operand)
                              end
                            else term
                      val index = pointer_bucket term
                      val _ = Array.update (abstraction_memo,index,
                        (term,result)::Array.sub (abstraction_memo,index))
                    in result end
              val source_substitutions = List.mapPartial
                (fn (source,variable) =>
                  if Portable.pointer_eq (source,variable) then NONE
                  else SOME {redex=variable,residue=source}) source_pairs
              (* Specialize only bounded local conversion laws, BEFORE word
                 and Boolean DAG realization. INST on the final theorem
                 would unfold the whole circuit, even for a renaming. *)
              fun specialize_local theorem =
                if List.null source_substitutions then theorem
                else
                  let
                    val maximum = SmtResource.scaled
                      SmtResource.max_skeleton_replay_dag_nodes
                    val _ = Option.isSome
                        (#raw_size source_admission maximum
                          (Thm.concl theorem)) orelse
                      SmtResource.node_limit "trust" maximum
                  in observed_inst source_substitutions theorem end
              val schematic_target = target
              val _ = trace_bridge "sources retained"
              val schematic_sources = !sources
              val arithmetic_leaf_ss = simpLib.++
                (bossLib.srw_ss(), wordsLib.WORD_BIT_EQ_ss)
              (* WordGraph realizes small producer laws at each node with
                 the actual source opaque. Do not abstract and then INST a
                 completed word conversion: that repeats whole-DAG work. *)
              val common_projection =
                if List.null source_substitutions andalso
                   List.all Term.is_var (!source_occurrences) then
                  fn term => SmtFpGraph.convert_word_projection_in
                    (Portable.HOLSusp.force fp_lowering) term
                else SmtFpGraph.convert_word_projection
              fun convert_word_node term =
                (common_projection term
                 handle Conv.UNCHANGED =>
                   let
                     val (head, _) = boolSyntax.strip_comb term
                     val _ = Term.is_const head orelse raise Conv.UNCHANGED
                     val {Thy, Name, ...} = Term.dest_thy_const head
                   in
                     if Thy = "smtfloatReplayWord" andalso
                        Name = "smtfp_cvc_unpacked_exponent" then
                       Conv.REWR_CONV
                         smtfloatReplayWordTheory.smtfp_cvc_unpacked_exponent_def
                         term
                     else if Thy = "smtfloatReplayWord" andalso
                             Name = "smtfp_cvc_unpacked_significand" then
                       Conv.REWR_CONV
                         smtfloatReplayWordTheory.smtfp_cvc_unpacked_significand_def
                         term
                     else if Thy = "words" andalso
                             Name = "word_compare" then
                       Conv.REWR_CONV
                         wordsTheory.word_compare_def term
                     else if Thy = "words" andalso
                             Name = "word_2comp" andalso
                             Term.type_of term =
                               wordsSyntax.mk_word_type
                                 (fcpSyntax.mk_int_numeric_type 1)
                          then
                       Conv.REWR_CONV
                         smtfloatReplayRoundingTheory.word1_neg term
                     else if Thy = "fcp" then
                       let
                         val (_, arguments) = boolSyntax.strip_comb term
                         val indexed = List.hd arguments
                         val (indexed_head, _) =
                           boolSyntax.strip_comb indexed
                         val _ = Term.is_const indexed_head orelse
                           raise Conv.UNCHANGED
                         val {Thy = indexed_theory,
                              Name = indexed_name, ...} =
                           Term.dest_thy_const indexed_head
                       in
                         if indexed_theory = "words" andalso
                            indexed_name = "word_compare" then
                           Conv.REWR_CONV
                             smtfloatReplayRoundingTheory.word_compare_index
                             term
                         else if indexed_theory = "words" andalso
                                 indexed_name = "word_add" then
                           (Conv.REWR_CONV
                              smtfloatReplayRoundingTheory.word_add_one_twice_index0
                              term
                            handle Feedback.HOL_ERR _ =>
                              Library.contain_sat blastLib.BIT_BLAST_CONV
                                term)
                         else if indexed_theory = "words" andalso
                                 List.exists (fn name =>
                                   indexed_name = name)
                                   ["word_and", "word_or", "word_xor",
                                    "word_1comp", "word_2comp"] then
                           Library.contain_sat blastLib.BIT_BLAST_CONV term
                         else raise Conv.UNCHANGED
                       end
                     else if List.exists (fn name => Thy = name)
                         ["bit", "prim_rec", "arithmetic"] then
                       simpLib.SIMP_CONV arithmetic_leaf_ss [] term
                     else raise Conv.UNCHANGED
                   end)
                handle Empty => raise Conv.UNCHANGED
              fun local_conversion conversion term =
                let
                  val schema = abstract_sources term
                  val theorem = conversion schema
                in SmtSkeletonProve.anchor_left term
                  (if Portable.pointer_eq (schema,term) then theorem
                   else specialize_local theorem)
                end
              val convert_fp_atom =
                if List.null source_substitutions then
                  SmtFpGraph.convert_atom_in
                    (Portable.HOLSusp.force fp_lowering)
                else local_conversion SmtFpGraph.convert_atom
              (* Actual FP/rounding sources are lexical data leaves, not
                 programs to normalize. Use the same exact stop list for
                 every word pass, including the small/cost-1 path. *)
              fun normalize_fp_words term =
                normalize_fp_word_data (!source_occurrences)
                  convert_word_node term
                handle error as Feedback.HOL_ERR _ =>
                  (trace_bridge ("opaque word conversion failed: " ^
                     Feedback.exn_to_string error); raise error)
              (* A single proof-local DAG walk determines whether a subtree
                 changes while building its checked equality.  NONE means
                 reflexivity suffices; only changed branches need MK_COMB.
                 This avoids a separate occurrence scan of large word
                 circuits before lowering their FP atoms. *)
              val fp_memo = Array.array
                (boolean_dag_bucket_count,
                 [] : (Term.term * Thm.thm option) list)
              val fp_lower_nodes = ref 0
              fun fp_memo_index term =
                boolean_dag_opaque_hash 4 term
              fun fp_memo_peek term =
                case List.find (fn (saved, _) =>
                    Portable.pointer_eq (saved, term))
                    (Array.sub (fp_memo, fp_memo_index term)) of
                  SOME (_, result) => SOME result
                | NONE => NONE
              fun fp_memo_insert term result =
                let val index = fp_memo_index term in
                  Array.update (fp_memo, index,
                    (term, result) :: Array.sub (fp_memo, index))
                end
              fun proof_or_refl term result =
                case result of
                  SOME theorem => theorem
                | NONE => Thm.REFL term
              (* The instantiated equality constant carries the operand
                 type; no traversal of either potentially large operand is
                 needed to inspect it. *)
              fun equality_operand_type term =
                let
                  val equality = Term.rator (Term.rator term)
                  val (operand_type, _) =
                    Type.dom_rng (Term.type_of equality)
                in operand_type end
              fun lower_fp_atoms term =
                case fp_memo_peek term of
                  SOME (SOME theorem) =>
                    SOME (SmtSkeletonProve.anchor_left term theorem)
                | SOME NONE => NONE
                | NONE =>
                    let
                      val _ = fp_lower_nodes := !fp_lower_nodes + 1
                      val _ = if !fp_lower_nodes mod 1000 = 0 then
                          trace_bridge ("FP lowering nodes=" ^
                            Int.toString (!fp_lower_nodes))
                        else ()
                      val atom = SmtFpGraph.lower_atom_domain term
                      val cacheable = atom andalso List.null
                        source_substitutions
                      val cached = if cacheable then
                          Redblackmap.peek (!(fp_atom_lowerings ()), term)
                        else NONE
                      val result =
                        case cached of
                          SOME proof => SOME
                            (SmtSkeletonProve.anchor_left term proof)
                        | NONE =>
                            if atom then
                              let
                                val _ = trace_bridge
                                  "FP atom lowering begin"
                                val proof = convert_fp_atom term
                                val _ = trace_bridge
                                  "FP atom lowering complete"
                              in SOME proof end
                            else if Term.is_comb term then
                              let
                                val operator = Term.rator term
                                val operand = Term.rand term
                                val operator_proof =
                                  lower_fp_atoms operator
                                val operand_proof =
                                  lower_fp_atoms operand
                              in
                                case (operator_proof, operand_proof) of
                                  (NONE, NONE) => NONE
                                | _ => SOME (Thm.MK_COMB
                                    (proof_or_refl operator operator_proof,
                                     proof_or_refl operand operand_proof))
                              end
                            else NONE
                      val result = Option.map
                        (SmtSkeletonProve.anchor_left term) result
                      val _ = fp_memo_insert term result
                      val _ = if cacheable then
                          (case result of
                             SOME theorem =>
                               fp_atom_lowerings () := Redblackmap.insert
                                 (!(fp_atom_lowerings ()), term, theorem)
                           | NONE => ())
                        else ()
                    in result end
              (* A deferred CPC obligation may be a Boolean FP clause as
                 well as an equality.  In the clause case the same checked
                 atom conversion transports the proposition directly. *)
              val equality_target = boolSyntax.is_eq schematic_target
              val (left, right) =
                if equality_target then
                  boolSyntax.dest_eq schematic_target
                else (schematic_target, boolSyntax.T)
              val _ = trace_bridge "FP lowering setup complete"
              val direct_fp_equality =
                equality_target andalso
                equality_operand_type schematic_target <> Type.bool
              val _ = trace_bridge "FP equality type classified"
              val left_conversion =
                if direct_fp_equality then Thm.REFL left
                else proof_or_refl left (lower_fp_atoms left)
              val _ = trace_bridge "left FP atoms lowered"
              val right_conversion =
                if direct_fp_equality then Thm.REFL right
                else proof_or_refl right (lower_fp_atoms right)
              val _ = trace_bridge "right FP atoms lowered"
              val left_residue = boolSyntax.rhs
                (Thm.concl left_conversion)
              val right_residue = boolSyntax.rhs
                (Thm.concl right_conversion)
              fun boolean_children term =
                case SmtSkeletonProve.skeleton_children term of
                  SOME children => SOME children
                | NONE =>
                    let
                      val (head, arguments) = boolSyntax.strip_comb term
                      val {Thy, Name, ...} = Term.dest_thy_const head
                    in
                      if Thy = "bool" andalso
                         List.exists (fn saved => Name = saved)
                           ["/\\", "\\/", "==>", "~"] then
                        SOME arguments
                      else NONE
                    end
                    handle Feedback.HOL_ERR _ => NONE
              fun normalize_words label passes term =
                let
                  fun loop 0 current = current
                    | loop remaining current =
                        let
                          val residue = boolSyntax.rhs (Thm.concl current)
                          val direct = convert_word_node residue
                            handle Conv.UNCHANGED => Thm.REFL residue
                          val direct_residue = boolSyntax.rhs
                            (Thm.concl direct)
                          val generated_skeleton = Option.isSome
                            (boolean_children direct_residue)
                          val graph =
                            if generated_skeleton then Thm.REFL direct_residue
                            else SmtResource.with_bitblast_step_time label
                              normalize_fp_words direct_residue
                              handle Conv.UNCHANGED => Thm.REFL direct_residue
                          val next = Thm.TRANS direct graph
                          val next_residue = boolSyntax.rhs (Thm.concl next)
                        in
                          if Term.aconv residue next_residue then current
                          else if generated_skeleton then
                            Thm.TRANS current next
                          else loop (remaining - 1)
                            (Thm.TRANS current next)
                        end
                in loop passes (Thm.REFL term) end
              fun normalize_boolean_atoms term =
                let
                  val memo = Array.array (boolean_dag_bucket_count,
                    [] : (Term.term * Thm.thm) list)
                  fun memo_peek term = Option.map #2 (List.find
                    (fn (saved,_) => Portable.pointer_eq (saved,term))
                    (Array.sub (memo,pointer_bucket term)))
                  val word_equality_laws = ref
                    ([] : (Type.hol_type * Term.term * Term.term *
                            Thm.thm) list)
                  fun word_equality_schema_direct current =
                    let
                      val (left, right) = boolSyntax.dest_eq current
                      val ty = equality_operand_type current
                      val _ = wordsSyntax.is_word_type ty orelse
                        raise ERR "trust" "not a word equality"
                      val width = Arbnum.toInt
                        (fcpLib.index_to_num
                          (wordsSyntax.dest_word_type ty))
                      val _ = width <= 256 orelse raise ERR "trust"
                        "word equality exceeds decomposition width"
                      val (left_var, right_var, law) =
                        case List.find (fn (saved_type, _, _, _) =>
                            Type.compare (saved_type, ty) = EQUAL)
                            (!word_equality_laws) of
                          SOME (_, saved_left, saved_right, saved_law) =>
                            (saved_left, saved_right, saved_law)
                        | NONE =>
                            let
                              val generic_left = Term.genvar ty
                              val generic_right = Term.genvar ty
                              fun bit word index = wordsSyntax.mk_word_bit
                                (numSyntax.mk_numeral
                                   (Arbnum.fromInt index), word)
                              val bit_equalities = List.tabulate (width,
                                fn index => boolSyntax.mk_eq
                                  (bit generic_left index,
                                   bit generic_right index))
                              fun conjunction [] = boolSyntax.T
                                | conjunction [term] = term
                                | conjunction (term :: rest) =
                                    boolSyntax.mk_conj
                                      (term, conjunction rest)
                              val schema_goal = boolSyntax.mk_eq
                                (boolSyntax.mk_eq
                                   (generic_left, generic_right),
                                 conjunction bit_equalities)
                              val _ = trace_bridge ("word equality law " ^
                                Int.toString width ^ " begin")
                              val generic_law =
                                wordsLib.WORD_DECIDE schema_goal
                              val _ = trace_bridge "word equality law complete"
                              val _ = word_equality_laws :=
                                (ty, generic_left, generic_right,
                                 generic_law) :: !word_equality_laws
                            in
                              (generic_left, generic_right, generic_law)
                            end
                    in
                      SOME (observed_inst
                        [{redex = left_var, residue = left},
                         {redex = right_var, residue = right}] law)
                    end
                  fun word_equality_schema current =
                    SmtResource.or_else
                      (fn () => word_equality_schema_direct current)
                      (fn () => NONE)
                  exception UncacheableBinder
                  fun native_cache_key current =
                    (SmtResource.dag_nodes_up_to_with_inspector
                       (fn node => if Term.is_abs node then
                           raise UncacheableBinder else ())
                       max_cached_theorem_dag_nodes current <=
                         max_cached_theorem_dag_nodes andalso
                     Option.isSome (SmtReplayImport.bounded_raw_size
                       max_cached_theorem_dag_nodes current))
                    handle UncacheableBinder => false
                  fun walk current =
                    case memo_peek current of
                      SOME theorem =>
                        SmtSkeletonProve.anchor_left current theorem
                    | NONE =>
                      let
                        (* A structural cache key is native work too. Large
                           realized DAGs stay in the pointer-local memo. *)
                        val cacheable = native_cache_key current
                        val cached = if cacheable then Redblackmap.peek
                            (!(fp_boolean_atom_normalizations ()),current)
                          else NONE
                      in case cached of
                           SOME theorem =>
                             SmtSkeletonProve.anchor_left current theorem
                         | NONE =>
                        let
                          val theorem =
                            case boolean_children current of
                              SOME _ =>
                                let
                                  val (head, arguments) =
                                    boolSyntax.strip_comb current
                                in List.foldl
                                  (fn (argument, function) =>
                                    Thm.MK_COMB (function, walk argument))
                                  (Thm.REFL head) arguments
                                end
                            | NONE =>
                                if Term.type_of current = Type.bool then
                                  let
                                    (* Normalize common word operands ONCE,
                                       before splitting equality into bits.
                                       Splitting first repeated a complete
                                       word replay beneath each projection. *)
                                    val base = normalize_words
                                      "cpc-trust-fp-equality-atom" 32 current
                                    val residue = boolSyntax.rhs
                                      (Thm.concl base)
                                  in
                                    case boolean_children residue of
                                      SOME _ => Thm.TRANS base (walk residue)
                                    | NONE =>
                                        (case word_equality_schema residue of
                                           NONE => base
                                         | SOME schema =>
                                             let val bits = boolSyntax.rhs
                                               (Thm.concl schema) in
                                               Thm.TRANS base
                                                 (Thm.TRANS schema (walk bits))
                                             end)
                                  end
                                else Thm.REFL current
                          val theorem =
                            SmtSkeletonProve.anchor_left current theorem
                          val index = pointer_bucket current
                          val _ = Array.update (memo,index,
                            (current,theorem)::Array.sub (memo,index))
                          val _ = if cacheable then
                            fp_boolean_atom_normalizations () :=
                              Redblackmap.insert
                                (!(fp_boolean_atom_normalizations ()),
                                 current,theorem)
                            else ()
                        in theorem end
                      end
                in walk term end
              val left_word =
                if direct_fp_equality then Thm.REFL left_residue
                else if abstract_large then Conv.QCONV
                  normalize_fp_words left_residue
                else normalize_words
                  "cpc-trust-fp-atom-normalize-left" 1 left_residue
              val _ = trace_bridge "left word atoms normalized"
              val right_word =
                if not equality_target orelse direct_fp_equality then
                  Thm.REFL right_residue
                else if abstract_large then Conv.QCONV
                  normalize_fp_words right_residue
                else normalize_words
                  "cpc-trust-fp-atom-normalize-right" 32 right_residue
              val _ = trace_bridge "right word atoms normalized"
              val left_theorem = Thm.TRANS left_conversion left_word
              val right_theorem = Thm.TRANS right_conversion right_word
              val normalized =
                if direct_fp_equality then
                  let
                    val atom = convert_fp_atom schematic_target
                    val atom_residue = boolSyntax.rhs (Thm.concl atom)
                    val word = normalize_boolean_atoms atom_residue
                  in Thm.TRANS atom word end
                else if equality_target then
                  let
                    val equality =
                      Term.rator (Term.rator schematic_target)
                  in Thm.MK_COMB
                    (Thm.MK_COMB (Thm.REFL equality, left_theorem),
                     right_theorem) end
                else left_theorem
              val normalized =
                SmtSkeletonProve.anchor_left schematic_target normalized
              val residue = boolSyntax.rhs (Thm.concl normalized)
              val _ = trace_bridge "FP bridge normalized"
              fun canonical_fact source =
                if not (Term.is_var source) andalso abstract_large then
                  let
                    val variable = #2 (valOf (List.find
                      (fn (saved,_) =>
                        Portable.pointer_eq (saved,source)) source_pairs))
                  in specialize_local (canonical_fact variable) end
                else case if Term.is_var source then
                    Redblackmap.peek
                      (!(fp_canonical_fact_laws ()), Term.type_of source)
                  else NONE of
                  SOME (generic_source, theorem) =>
                    observed_inst
                      [{redex = generic_source, residue = source}] theorem
                | NONE => let
                  val base = Drule.ISPECL [source]
                    (Drule.GEN_ALL
                      smtfloatReplayRoundingTheory.smtfp_rep_canonical_fields)
                  val formula = Thm.concl base
                  val beta = Conv.TOP_DEPTH_CONV Thm.BETA_CONV formula
                    handle Conv.UNCHANGED => Thm.REFL formula
                  val beta_residue = boolSyntax.rhs (Thm.concl beta)
                  val lowered = proof_or_refl beta_residue
                    (lower_fp_atoms beta_residue)
                  val lowered_residue = boolSyntax.rhs (Thm.concl lowered)
                  val word = normalize_boolean_atoms lowered_residue
                  val theorem = Thm.EQ_MP word
                    (Thm.EQ_MP lowered (Thm.EQ_MP beta base))
                  val _ =
                    if Term.is_var source then
                      fp_canonical_fact_laws () := Redblackmap.insert
                        (!(fp_canonical_fact_laws ()), Term.type_of source,
                         (source, theorem))
                    else ()
                in theorem end
              fun rounding_fact source =
                Drule.SPECL [source] rounding_partition_law
              val canonical_facts = List.map
                (fn source =>
                  if is_rounding_type (Term.type_of source) then
                    rounding_fact source
                  else canonical_fact source) schematic_sources
              val _ = trace_bridge "canonical facts proved"
              fun prove_from assumptions proofs =
                let
                  val implication = List.foldr boolSyntax.mk_imp
                    residue assumptions
                  (* A counterexample rejects this schematic binding.
                     Contextual replay can still prove the concrete goal. *)
                  fun on_model _ =
                    if candidate_validation then raise FpBindingCounterexample
                    else raise ERR "trust"
                      "normalized FP atom bridge is not valid"
                  val theorem = prove_boolean_circuit_tautology_using on_model
                    (!source_occurrences) implication
                in List.foldl
                  (fn (proof, result) => Thm.MP result proof)
                  theorem proofs
                end
              val proof = prove_from
                (List.map Thm.concl canonical_facts) canonical_facts
              val _ = trace_bridge "Boolean circuit proved"
              val schematic = Thm.EQ_MP (Thm.SYM normalized) proof
              val _ = trace_bridge "FP bridge transported"
              val _ = trace_bridge "FP bridge closed without final INST"
            in schematic end
      fun replay_fp_atom_bridge () =
        let
          (* Matching a concrete cached bridge against a large FP circuit
             may traverse its unfolded tree.  This bounded rigid-skeleton
             check only rejects impossible matches; variables remain
             wildcards and every survivor still goes through match_term. *)
          fun compatible 0 _ _ = true
            | compatible depth pattern actual =
                if Portable.pointer_eq (pattern,actual) then true
                else if Term.is_var pattern then true
                else if Term.is_const pattern then
                  Term.is_const actual andalso
                  let
                    val left = Term.dest_thy_const pattern
                    val right = Term.dest_thy_const actual
                  in #Thy left = #Thy right andalso
                     #Name left = #Name right end
                else if Term.is_comb pattern then
                  Term.is_comb actual andalso
                  compatible (depth - 1)
                    (Term.rator pattern) (Term.rator actual) andalso
                  compatible (depth - 1)
                    (Term.rand pattern) (Term.rand actual)
                (* This is routing, not binder admission or equality
                   evidence. Do not open either possibly huge body. *)
                else if Term.is_abs pattern then Term.is_abs actual
                else false
          val trace =
            cpc_trace_on ()
          fun report message =
            if trace then
              (Feedback.HOL_MESG ("CPC FP bridge: " ^ message);
               TextIO.flushOut TextIO.stdOut)
            else ()
          (* Native matching unfolds applications even when the physical
             DAG is tiny. Large proofs are reusable only at their exact
             producer-owned conclusion; they are not schematic cache keys. *)
          exception UncacheableFpBinder
          fun native_cache_key term =
            (SmtResource.dag_nodes_up_to_with_inspector
               (fn node => if Term.is_abs node then
                  raise UncacheableFpBinder else ())
               max_cached_theorem_dag_nodes term <=
                 max_cached_theorem_dag_nodes andalso Option.isSome
               (SmtReplayImport.bounded_raw_size
                 max_cached_theorem_dag_nodes term))
            handle UncacheableFpBinder => false
          val native_cache_target = native_cache_key target
          fun instantiate theorem =
            if Portable.pointer_eq (Thm.concl theorem,target) then
              SOME theorem
            else if not native_cache_target orelse
                not (native_cache_key (Thm.concl theorem)) then NONE
            else SmtResource.with_resource_step_time "Skeleton"
              "cpc-fp-bridge-cache-match"
              (fn theorem =>
                let
                  val proof = Drule.INST_TY_TERM
                    (Term.match_term (Thm.concl theorem) target) theorem
                in
                  if Term.aconv (Thm.concl proof) target then SOME proof
                  else NONE
                end) theorem
            handle Feedback.HOL_ERR _ => NONE
          fun cached [] = NONE
            | cached (theorem :: rest) =
                (case instantiate theorem of
                   SOME proof => SOME proof
                 | NONE => cached rest)
          val candidates = List.filter
            (fn theorem => compatible 8 (Thm.concl theorem) target)
            (!(fp_atom_bridge_laws ()))
          val _ = report ("cache candidates=" ^
            Int.toString (List.length candidates) ^ "/" ^
            Int.toString (List.length (!(fp_atom_bridge_laws ()))))
        in
          case cached candidates of
            SOME proof => (report "cache hit"; proof)
          | NONE =>
              let
                val _ = report "cache miss; reconstructing bridge"
                (* Its Term.compare-keyed memos cost unfolded-tree time on
                   a shared DAG; bound it like the cache match above. *)
                val proof = SmtResource.with_resource_step_time "Skeleton"
                  "cpc-fp-bridge-reconstruct"
                  replay_fp_atom_bridge_uncached ()
                  handle error =>
                    (report ("reconstruction failed: " ^
                       Feedback.exn_to_string error); raise error)
                val symmetric =
                  if boolSyntax.is_eq (Thm.concl proof) then
                    [Thm.SYM proof]
                  else []
                val _ = fp_atom_bridge_laws () :=
                  proof :: (symmetric @ !(fp_atom_bridge_laws ()))
              in proof end
        end
      fun replay_fp_contextual () =
        let
          val context = SmtSkeletonDispatch.new_context arith_prove
          fun without_hypotheses () =
            #theorem (SmtSkeletonDispatch.prove context target)
          fun with_hypotheses () =
            let
              val hypotheses = context_terms ()
              val implication =
                List.foldr boolSyntax.mk_imp target hypotheses
              val {theorem, ...} =
                SmtSkeletonDispatch.prove context implication
            in
              List.foldl
                (fn (hypothesis, result) =>
                  Thm.MP result (Thm.ASSUME hypothesis))
                theorem hypotheses
            end
          val theorem = without_hypotheses ()
            handle Feedback.HOL_ERR _ => with_hypotheses ()
        in
          discharge_prems theorem
        end
      (* A CPC TRUST step is never accepted as a theorem.  Retain its exact
         proposition only as a deferred hypothesis; [check_proof_impl]
         removes it solely when another checked certificate step proves the
         same proposition independently. *)
      fun deferred_fp_trust () =
        let
          (* Deferral is only for the first certificate pass.  During
             closure the caller requires an independent checked proof;
             recreating ASSUME here cannot discharge the obligation and
             can traverse an enormous instantiated witness unnecessarily. *)
          val _ = not allow_defer andalso raise ERR "trust"
            "forced FP checking could not prove the deferred obligation"
          val seen = ref ([] : Term.term list)
          val variables = ref ([] : Term.term list)
          fun visited term =
            List.exists (fn saved => Portable.pointer_eq (saved, term))
              (!seen)
          fun visit term =
            if visited term then ()
            else
              (seen := term :: !seen;
               if Term.is_var term then
                 if List.exists (fn variable => Term.aconv variable term)
                     (!variables) then ()
                 else variables := term :: !variables
               else List.app visit (SmtResource.term_children term))
          val target_dag = SmtResource.dag_nodes_up_to 257 target
          val _ = if target_dag <= 256 then visit target else ()
          val variables = List.rev (!variables)
          fun private_marker variable =
            CPC_ProofParser.is_cpc_fp_private_marker variable
        in
          if target_dag > 256 orelse List.null variables orelse
             List.exists private_marker variables then
            Thm.ASSUME target
          else
            let val closed =
              boolSyntax.list_mk_forall (variables, target)
            in Drule.SPECL variables (Thm.ASSUME closed) end
        end
      fun replay_seq () =
        let
          val context =
            HOLset.listItems (#asserted_hyps state) @ scoped_hypotheses state @
            List.map Thm.concl prems
          val thm =
            SmtResource.budget_ladder
              (fn budget => SmtSeqProve.seq_rung admit budget target)
              [fn budget =>
                SmtSeqProve.contextual_rung admit budget context target]
        in
          List.foldl (fn (premise, proved) => Drule.PROVE_HYP premise proved)
            thm prems
        end
      fun string_context () =
        List.exists SmtStringProve.has_string_theory_term
          (target :: context_terms ())
      fun replay_string () =
        let
          val context =
            HOLset.listItems (#asserted_hyps state) @ scoped_hypotheses state @
            List.map Thm.concl prems
          val thm =
            SmtStringProve.string_rewrite_prove target
            handle Feedback.HOL_ERR _ =>
              SmtStringProve.string_prove arith_prove target
            handle Feedback.HOL_ERR _ =>
              SmtStringProve.string_contextual_prove context target
        in
          List.foldl (fn (premise, proved) => Drule.PROVE_HYP premise proved)
            thm prems
        end
      fun set_context () =
        List.exists SmtArrayProve.has_set_term (target :: context_terms ())
      fun bag_context () =
        List.exists SmtBagProve.has_native_bag_encoding
          (target :: context_terms ())
      val fp_term_dag = SmtResource.exists_subterm (fn term =>
        Term.is_const term andalso
        let val {Thy, ...} = Term.dest_thy_const term
        in Thy = "smtfloat" orelse Thy = "binary_ieee" end)
      fun fp_context () =
        List.exists fp_term_dag (target :: context_terms ())
      fun has_private_fp_marker root =
        let
          val seen = ref (HOLset.empty Term.compare)
          fun visit term =
            if HOLset.member (!seen, term) then false
            else
              let
                val _ = seen := HOLset.add (!seen, term)
              in
                if Term.is_var term then
                  CPC_ProofParser.is_cpc_fp_private_marker term
                else List.exists visit (SmtResource.term_children term)
              end
        in visit root end
      fun replay_boolean_case_rewrite () =
        let
          val (left, right) = boolSyntax.dest_eq target
          val _ = Term.type_of left = Type.bool andalso
                  Term.type_of right = Type.bool orelse
            raise ERR "trust" "not a Boolean equality"
          fun condition_matches pivot encoding =
            let
              val (first, second) = boolSyntax.dest_eq encoding
              fun conditional term =
                let val (condition, _, _) = boolSyntax.dest_cond term
                in Term.aconv condition pivot end
                handle Feedback.HOL_ERR _ => false
            in conditional first orelse conditional second end
            handle Feedback.HOL_ERR _ => false
          fun prove pivot encoding =
            let
              val _ = condition_matches pivot encoding orelse
                raise ERR "trust"
                  "Boolean equality is not a direct conditional encoding"
              val trace =
                cpc_trace_on ()
                andalso SmtResource.dag_nodes_up_to 257 target > 256
              fun report stage =
                if trace then
                  (Feedback.HOL_MESG
                    ("CPC Boolean case bridge: " ^ stage);
                   TextIO.flushOut TextIO.stdOut)
                else ()
              fun case_proof condition goal =
                Tactical.TAC_PROOF (([], goal),
                  Tactical.THEN (Tactic.BOOL_CASES_TAC condition,
                    bossLib.ASM_SIMP_TAC (bossLib.srw_ss()) []))
              fun schematic () =
                let
                  val variable = Term.genvar Type.bool
                  val goal = Term.subst
                    [{redex = pivot, residue = variable}] target
                  val _ = report "schematic goal ready"
                  val theorem = case_proof variable goal
                in observed_inst
                  [{redex = variable, residue = pivot}] theorem end
              val _ = report "schematic attempt"
            in
              (SmtResource.with_resource_step_time "Skeleton"
                "cpc-trust-boolean-case-schema" schematic ()
               handle Feedback.HOL_ERR _ =>
                 (report "bounded concrete fallback";
                  SmtResource.with_resource_step_time "BitVector"
                    "cpc-trust-boolean-case-concrete"
                    (fn () => case_proof pivot target) ()))
            end
        in
          prove left right handle Feedback.HOL_ERR _ => prove right left
        end
      fun replay_fp_eq_components () =
        let
          val (variables, body) =
            if boolSyntax.is_forall target then
              boolSyntax.strip_forall target
            else ([], target)
          val (left, _) = boolSyntax.dest_eq body
          val (head, arguments) = boolSyntax.strip_comb left
          val {Thy, Name, ...} = Term.dest_thy_const head
          val _ = Thy = "smtfloat" andalso Name = "smtfp_eq" orelse
            raise ERR "trust" "not an smtfp_eq component rewrite"
          val theorem = Drule.ISPECL arguments smtfp_eq_components_law
          val _ = Term.aconv (Thm.concl theorem) body orelse
            raise ERR "trust" "smtfp_eq component endpoint mismatch"
        in List.foldr
          (fn (variable, result) => Thm.GEN variable result)
          theorem variables
        end
      fun fp_atom_rewrite_target () =
        let
          val body =
            if boolSyntax.is_forall target then
              #2 (boolSyntax.strip_forall target)
            else target
          val (left, right) = boolSyntax.dest_eq body
        in
          if SmtFpGraph.lower_atom_domain left then true
          else if SmtFpGraph.lower_atom_domain right then true
          else Term.type_of left <> Type.bool andalso
            SmtFpGraph.lower_atom_domain body
        end
        handle Feedback.HOL_ERR _ => false
      fun direct_fp_equality_target () =
        let
          val (left, right) = boolSyntax.dest_eq target
          val (left_head, _) = boolSyntax.strip_comb left
          val (right_head, _) = boolSyntax.strip_comb right
          fun fp_head head =
            let val {Thy, ...} = Term.dest_thy_const head
            in Thy = "smtfloat" orelse Thy = "binary_ieee" end
            handle Feedback.HOL_ERR _ => false
        in
          Term.type_of left <> Type.bool andalso
          Term.type_of left = Term.type_of right andalso
          (fp_head left_head orelse fp_head right_head) andalso
          SmtFpGraph.lower_atom_domain target
        end
        handle Feedback.HOL_ERR _ => false
      fun fp_word_bridge_target () =
        let
          val (left, _) = boolSyntax.dest_eq target
          fun fp_head term =
            let
              val (head, _) = boolSyntax.strip_comb term
              val {Thy, ...} = Term.dest_thy_const head
            in Thy = "smtfloat" orelse Thy = "binary_ieee" end
            handle Feedback.HOL_ERR _ => false
          fun fp_value_equality term =
            boolSyntax.is_eq term andalso
            let val (first, second) = boolSyntax.dest_eq term in
              Term.type_of first <> Type.bool andalso
              Term.type_of first = Term.type_of second andalso
              (fp_head first orelse fp_head second orelse
               (candidate_validation andalso
                SmtFpGraph.lower_atom_domain term))
            end
        in Term.type_of left = Type.bool andalso fp_value_equality left end
        handle Feedback.HOL_ERR _ => false
      fun direct_fp_lemma () =
        (if boolSyntax.is_imp target then SOME (implication_congruence target)
         else if boolSyntax.is_eq target andalso
                 boolSyntax.is_eq (boolSyntax.lhs target) andalso
                 is_rounding_type (Term.type_of
                   (boolSyntax.lhs (boolSyntax.lhs target))) then
           SOME (rounding_comparison target)
         else NONE)
        handle Feedback.HOL_ERR _ => NONE
      fun word_equality_target () =
        let val (left, right) = boolSyntax.dest_eq target
        in
          wordsSyntax.is_word_type (Term.type_of left) andalso
          Term.type_of left = Term.type_of right
        end
        handle Feedback.HOL_ERR _ => false
      val force_fp = force_fp orelse
        (not allow_defer andalso fp_term_dag target)
      fun scoped_bounds () =
        let
          val root = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_real_root"}
          val scope = scoped_hypotheses state
          val _ = List.exists (SmtResource.exists_dag (Term.same_const root))
              (scope @ List.map Thm.concl prems) orelse
            raise ERR "trust" "no scoped real-root contradiction"
        in
          (* An inconsistent interval suffices independently of any
             additional bounds stated using indexed algebraic roots. *)
          SmtNonlinearProve.refute_bounded (List.map Thm.ASSUME scope @ prems)
        end
      fun general () =
        exact (profile "CPC(rung:trust/step)" (SmtStepProve.prove prems) target)
      fun arithmetic () =
        SmtResource.or_else
          (checked (profile "CPC(rung:trust/scoped_arithmetic)"
             prove_scoped_arithmetic))
          (checked (profile "CPC(rung:trust/rdiv)" replay_rdiv))
      fun specialized () =
      if allow_defer andalso Option.isSome (#private_const_hyps state)
          andalso has_private_const target then
        (Option.app (fn obligations =>
           obligations := HOLset.add (!obligations,target))
           (#private_const_hyps state);
         Thm.ASSUME target)
      else if allow_defer andalso has_private_fp_marker target then
        profile "CPC(rung:trust/fp_deferred)" deferred_fp_trust ()
      else if force_fp andalso word_equality_target () then
        checked_next_fp
          (fn () => profile "CPC(rung:trust/fp-word-circuit)"
            word_circuit replay_fp_word_circuit)
          (fn () => profile "CPC(rung:trust/fp_deferred)"
            deferred_fp_trust ())
      else if force_fp orelse fp_term_dag target then
        (case direct_fp_lemma () of
           SOME proof => proof
         | NONE =>
        if direct_fp_equality_target () then
          checked_next_fp
            (fn () => profile "CPC(rung:trust/fp)" replay_fp ())
            (fn () => checked_next_fp
              (fn () => profile "CPC(rung:trust/fp-atom-bridge)"
                replay_fp_atom_bridge ())
              (fn () => profile "CPC(rung:trust/fp_deferred)"
                deferred_fp_trust ()))
        else if fp_word_bridge_target () then
          if not allow_defer then
            checked_next_fp
              (fn () => profile "CPC(rung:trust/fp-atom-bridge)"
                replay_fp_atom_bridge ())
              (fn () => profile "CPC(rung:trust/fp_deferred)"
                deferred_fp_trust ())
          else profile "CPC(rung:trust/fp_deferred)" deferred_fp_trust ()
        else if fp_atom_rewrite_target () then
          if allow_defer andalso
             (has_private_fp_marker target orelse
              SmtResource.dag_nodes_up_to 2001 target > 2000) then
            profile "CPC(rung:trust/fp_deferred)" deferred_fp_trust ()
          else
            checked_next_fp
              (fn () => profile "CPC(rung:trust/boolean-case-rewrite)"
                replay_boolean_case_rewrite ())
              (fn () => checked_next_fp
                (fn () => profile "CPC(rung:trust/fp-eq-components)"
                  replay_fp_eq_components ())
                (fn () =>
                  let
                    fun native () = profile "CPC(rung:trust/fp)"
                      replay_fp ()
                    fun bridge () =
                      profile "CPC(rung:trust/fp-atom-bridge)"
                        replay_fp_atom_bridge ()
                    fun defer () =
                      profile "CPC(rung:trust/fp_deferred)"
                        deferred_fp_trust ()
                    val large = SmtResource.dag_nodes_up_to
                      (max_cached_theorem_dag_nodes + 1) target >
                      max_cached_theorem_dag_nodes
                  in
                    (* A large FP operand is schematic in the checked atom
                       bridge.  Try that bounded route before asking the
                       native prover to expand its full bit circuit. *)
                    if large then checked_next_fp bridge
                      (fn () => checked_next_fp native defer)
                    else checked_next_fp native
                      (fn () => checked_next_fp bridge defer)
                  end))
        else if SmtResource.dag_nodes_up_to 257 target > 256 then
          if not allow_defer then
            checked_next_fp
              (fn () => profile "CPC(rung:trust/fp-atom-bridge)"
                replay_fp_atom_bridge ())
              (fn () => profile "CPC(rung:trust/fp_deferred)"
                deferred_fp_trust ())
          else profile "CPC(rung:trust/fp_deferred)" deferred_fp_trust ()
        else
          checked_next_fp
            (fn () => profile "CPC(rung:trust/fp-word-bridge)"
              (SmtResource.with_resource_step_time "Skeleton"
                "cpc-fp-word-bridge" replay_fp_word_bridge) ())
            (fn () => checked_next_fp
              (fn () => profile "CPC(rung:trust/fp_contextual)"
                replay_fp_contextual ())
              (fn () => checked_next_fp
                (fn () => profile "CPC(rung:trust/fp)" replay_fp ())
                (fn () => profile "CPC(rung:trust/fp_deferred)"
                  deferred_fp_trust ()))))
      else if (case Lib.total boolSyntax.dest_eq target of
                 SOME (left, _) =>
                   ((let
                       val (variable, body) = boolSyntax.dest_forall left
                       val condition = boolSyntax.dest_neg
                         (Lib.fst (boolSyntax.dest_disj body))
                       val (operand, value) = boolSyntax.dest_eq condition
                     in wordsSyntax.is_word_type (Term.type_of variable)
                       andalso Term.aconv operand
                         (wordsSyntax.mk_word_1comp variable)
                       andalso not (Term.free_in variable value)
                     end) handle Feedback.HOL_ERR _ => false)
               | NONE => false) then
        profile "CPC(rung:trust/word-involution)"
          (fn () => Tactical.TAC_PROOF (([], target),
             metisLib.METIS_TAC [wordsTheory.WORD_NOT_NOT])) ()
      else if SmtSeqProve.has_seq_type target then
        profile "CPC(rung:trust/seq)" replay_seq ()
      else if string_context () then
        profile "CPC(rung:trust/string)" replay_string ()
      else if bag_context () then
        SmtResource.budget_ladder
          (profile "CPC(rung:trust/bag)" (checked_rung replay_bag))
          [profile "CPC(rung:trust/bag_context)" (checked_rung prove_scoped_bag)]
      else if set_context () then
        profile "CPC(rung:trust/set)" replay_set ()
      else if fp_context () then
        profile "CPC(rung:trust/fp_deferred)" deferred_fp_trust ()
      else if allow_defer then arithmetic ()
      else SmtResource.or_else arithmetic general
      fun attempt () =
        (if Term.aconv target boolSyntax.F andalso
            not (null (#scope_hyps state)) then
           SmtResource.or_else (checked scoped_bounds) (checked specialized)
         else checked specialized ())
        handle Conv.UNCHANGED => raise ERR "trust" "conversion did not apply"
    in
      (* Closure of a previously deferred step retains its own checked
         ladder and may leave an assumption for the source-context proof. *)
      if allow_defer then SmtResource.or_else attempt general
      else checked specialized ()
    end)

  val replay_trust_admitted_mode =
    replay_trust_admitted_mode_using bounded_fp_word_circuit NONE

  fun replay_trust_admitted admit state prems target =
    replay_trust_admitted_mode_using bounded_fp_word_circuit NONE
      false admit true false state prems target

  fun replay_ite_eq args =
    let
      val ite_tm = expect_one_arg "ite_eq" args
      val (condition, then_tm, else_tm) = boolSyntax.dest_cond ite_tm
      val target = boolSyntax.mk_cond
        (condition, boolSyntax.mk_eq (ite_tm, then_tm),
         boolSyntax.mk_eq (ite_tm, else_tm))
      fun prove schema = Tactical.TAC_PROOF (([], schema),
        Tactical.THEN (Tactic.COND_CASES_TAC,
          bossLib.ASM_SIMP_TAC boolSimps.bool_ss []))
    in schematic prove [condition, then_tm, else_tm] target end

  fun replay_ite_elim1 prems = replay_clausal_elimination
    ClausalPlan.IteElim1 prems

  fun replay_ite_elim2 prems = replay_clausal_elimination
    ClausalPlan.IteElim2 prems

  (* cvc5's NOT_ITE_ELIM1/2: from ~(ite C F1 F2), ~C \/ ~F1 and C \/ ~F2.
     A premise canonical replay reduced to T is kept, as for ite_elim. *)
  fun replay_not_ite_elim1 prems = replay_clausal_elimination
    ClausalPlan.NotIteElim1 prems

  fun replay_not_ite_elim2 prems = replay_clausal_elimination
    ClausalPlan.NotIteElim2 prems

  fun check_scope_hypotheses hyp (state : state) thm =
    let
      val allowed = HOLset.addList
        (#asserted_hyps state, scoped_hypotheses state)
      val obligations = case #private_const_hyps state of
          NONE => Term.empty_tmset
        | SOME recorded => HOLset.filter (fn tm => not (Term.aconv tm hyp))
            (!recorded)
      val allowed = HOLset.union (allowed,obligations)
      val _ = HOLset.isSubset (Thm.hypset thm, allowed) orelse
        raise ERR "scope"
          ("CPC scope pop did not close all of its local assumptions; " ^
           "popped=" ^ Library.term_to_string hyp ^ "; residual=" ^
           String.concatWith ", " (List.map Library.term_to_string
             (HOLset.listItems (HOLset.difference (Thm.hypset thm, allowed)))))
    in () end

  (* Canonical replay can leave truth as support. Remove it before auditing
     the hypotheses that survive a scope pop. *)
  fun discharge_scope hyp premise =
    Thm.DISCH hyp
      (if HOLset.member (Thm.hypset premise, boolSyntax.T) then
         Drule.PROVE_HYP boolTheory.TRUTH premise
       else premise)

  (* Record the scope's antecedents and result after decomposing them, before
     assembling the theorem. A single antecedent introduces no conjunction. *)
  fun process_scope_with_record strong_canon args prems record =
    let
      val process_scope_timer =
        if OS.Process.getEnv "HOL4_CPC_REPLAY_SHAPE" = SOME "1" then
          SOME (Timer.startRealTimer ()) else NONE
      fun process_scope_mark phase = case process_scope_timer of NONE => ()
        | SOME timer =>
            if OS.Process.getEnv "HOL4_CPC_REPLAY_SHAPE" = SOME "1" then
              Feedback.HOL_MESG
                ("CPCPROCESSSCOPE phase=" ^ phase ^ " time=" ^
                 Time.toString (Timer.checkRealTimer timer))
            else ()
      val premise = expect_one_premise "process_scope" prems
      (* The CPC printer records the original body conclusion as its sole
         argument.  Stop uncurrying at that exact term: the body itself may
         be an implication, which is not an additional scoped assumption. *)
      val scope_result = case args of [tm] => tm
        | _ => raise ERR "process_scope" "expected one CPC :args term"
      fun dest_scope tm acc =
        if shared_aconv tm scope_result then (List.rev acc, NONE)
        else if boolSyntax.is_imp_only tm andalso
                not (boolSyntax.is_imp_only scope_result) then
          let val (antecedent, consequent) = boolSyntax.dest_imp tm
          in dest_scope consequent (antecedent :: acc) end
        else if shared_aconv
          (canonical_term tm) (canonical_term scope_result)
        then (List.rev acc, SOME tm)
        else if boolSyntax.is_imp_only tm then
          let val (antecedent, consequent) = boolSyntax.dest_imp tm
          in dest_scope consequent (antecedent :: acc) end
        else (List.rev acc, SOME tm)
      fun mk_conj [tm] = tm
        | mk_conj (tm :: rest) = boolSyntax.mk_conj (tm, mk_conj rest)
        | mk_conj [] = raise ERR "process_scope" "empty scope implication"
      val (antecedents, normalized_result) =
        dest_scope (Thm.concl premise) []
      val _ = process_scope_mark "dest"
      val conjunction = mk_conj antecedents
      val recorded = record premise antecedents scope_result
      val target = if Term.aconv scope_result boolSyntax.F then
        boolSyntax.mk_neg conjunction
      else boolSyntax.mk_imp (conjunction, scope_result)
      val conjunction_thm = Thm.ASSUME conjunction
      fun conjunct_theorems expected theorem =
        case expected of
          [] => raise ERR "process_scope" "empty conjunction proof"
        | [_] => [theorem]
        | _ :: rest =>
            Thm.CONJUNCT1 theorem ::
            conjunct_theorems rest (Thm.CONJUNCT2 theorem)
      val antecedent_theorems =
        conjunct_theorems antecedents conjunction_thm
      val applied = List.foldl
        (fn (antecedent, implication) => Thm.MP implication antecedent)
        premise antecedent_theorems
      val _ = process_scope_mark "apply"
      val normalized = case normalized_result of
          NONE => applied
        | SOME tm =>
            let
              fun bridge canon =
                let
                  val tm_norm = canon tm
                  val result_norm = canon scope_result
                in Thm.TRANS tm_norm (Thm.SYM result_norm) end
              fun arithmetic_bridge () =
                let
                  val tm_norm = SmtReplayCanon.cpc_canon_conv tm
                  val result_norm =
                    SmtReplayCanon.cpc_canon_conv scope_result
                  val normalized_tm = boolSyntax.rhs (Thm.concl tm_norm)
                  val normalized_result =
                    boolSyntax.rhs (Thm.concl result_norm)
                  val middle = arith_prove
                    (boolSyntax.mk_eq (normalized_tm, normalized_result))
                in
                  Thm.TRANS tm_norm
                    (Thm.TRANS middle (Thm.SYM result_norm))
                end
              val bridge =
                bridge SmtReplayCanon.cpc_canon_conv
                handle Feedback.HOL_ERR _ =>
                  (arithmetic_bridge ()
                   handle Feedback.HOL_ERR _ =>
                     (bridge strong_canon
                      handle Feedback.HOL_ERR holerr =>
                        raise ERR "process_scope"
                          ("scope result canonicalization failed; local=" ^
                           Library.term_to_string tm ^ "; expected=" ^
                           Library.term_to_string scope_result ^ "; " ^
                           Feedback.message_of holerr)))
            in Thm.EQ_MP bridge applied end
      val _ = process_scope_mark "normalize"
      val discharged = Thm.DISCH conjunction normalized
      val result =
        if Term.aconv scope_result boolSyntax.F then Thm.NOT_INTRO discharged
        else discharged
    in
      if Term.aconv (Thm.concl result) target then (result, recorded)
      else raise ERR "process_scope" "direct scope normalization shape mismatch"
    end

  (* Fixed owned producer. Record the topology while constructing THIS
     scope result; never recover n-ary grouping from its checked conclusion.
     Every incoming antecedent remains one occurrence, with its original
     child provenance. A single antecedent introduces no AND constructor. *)
  fun replay_process_scope_with_boundary strong_canon located_args
      premise_steps =
    let
      val args = List.map (#term : located_term -> Term.term) located_args
      val prems = List.map step_theorem premise_steps
      fun record premise antecedents scope_result =
        let
          val incoming = case premise_steps of [premise] =>
              step_provenance premise
            | _ => raise ERR "process_scope" "expected actual premise record"
          fun record_children [] _ _ = []
            | record_children (antecedent :: rest) term provenance =
                let
                  val (left, right) = binary_occurrences "process_scope"
                    boolSyntax.dest_imp {term = term, provenance = provenance}
                  val _ = if shared_aconv (#term left) antecedent then ()
                    else raise ERR "process_scope"
                      "actual scope antecedent differs from constructor recipe"
                  val (left_provenance, right_provenance) =
                    case (#provenance left, #provenance right) of
                      (l as UnavailableProvenance _,
                       r as UnavailableProvenance _) =>
                        if definitely_no_conjunction provenance then
                          (AtomicProvenance, AtomicProvenance) else (l, r)
                    | exact => exact
                in left_provenance ::
                  record_children rest (#term right) right_provenance end
          val children = record_children antecedents (Thm.concl premise)
            incoming
          val conjunction_provenance = case children of [one] => one
            | [] => raise ERR "process_scope" "empty scope topology"
            | _ => ConjunctionProvenance (ProcessScopeConjunction,children)
          val body_provenance = case located_args of [body] => #provenance body
            | _ => raise ERR "process_scope" "expected actual body argument"
        in
          if Term.aconv scope_result boolSyntax.F then
            ApplicationProvenance ("not",[conjunction_provenance])
          else ApplicationProvenance
            ("=>",[conjunction_provenance,body_provenance])
        end
      val (theorem, provenance) =
        process_scope_with_record strong_canon args prems record
    in {theorem = theorem,provenance = provenance} end

  fun replay_not_and (premise_steps : replayed_step list) =
    let
      val premise_step = case premise_steps of
          [premise_step] => premise_step
        | _ => raise ERR "not_and" "expected exactly one CPC premise"
      val premise = step_theorem premise_step
      val conjunction =
        (boolSyntax.dest_neg (Thm.concl premise)
         handle Feedback.HOL_ERR _ =>
           let
             val (antecedent, consequent) =
               boolSyntax.dest_imp (Thm.concl premise)
             val _ = Term.aconv consequent boolSyntax.F orelse
               raise ERR "not_and" "implication consequent is not false"
           in antecedent end)
        handle Feedback.HOL_ERR _ => raise ERR "not_and"
          ("premise is neither a negation nor an implication to false: " ^
           Library.term_to_string (Thm.concl premise))
      val provenance = case step_provenance premise_step of
          ApplicationProvenance (_, operand :: _) => operand
        | other => other
      val conjuncts = connective_operands
        {term = conjunction, provenance = provenance}
      val target = mk_disj_terms (List.map boolSyntax.mk_neg conjuncts)
    in schematic_consequence conjuncts premise target end

  fun replay_not_or_elim args (premise_steps : replayed_step list) =
    let
      val premise_step = case premise_steps of
          [premise_step] => premise_step
        | _ => raise ERR "not_or_elim" "expected exactly one CPC premise"
      val premise = step_theorem premise_step
      val index_term = expect_one_arg "not_or_elim" args
      val index = operand_index "not_or_elim"
        (numSyntax.dest_numeral index_term
         handle Feedback.HOL_ERR _ =>
           numSyntax.dest_numeral (intSyntax.dest_injected index_term))
      val disjunction = boolSyntax.dest_neg (Thm.concl premise)
      val provenance = case step_provenance premise_step of
          ApplicationProvenance ("not", [operand]) => operand
        | _ => UnavailableProvenance
            "not_or_elim premise lacks exact negation syntax"
      val operands = connective_operands
        {term = disjunction, provenance = provenance}
      fun nth items =
        List.nth (items, index)
        handle Subscript => raise ERR "not_or_elim"
          "CPC disjunction index is outside the premise"
      val selected = nth operands
      val theorem = Thm.NOT_INTRO (Thm.DISCH selected
        (Thm.MP premise (disjunction_from_operand operands selected)))
      val selected_provenance =
        case provenance of
          ApplicationProvenance ("or", children) =>
            ApplicationProvenance ("not", [nth children])
        | _ => UnavailableProvenance
            "not_or_elim selected an operand without exact syntax"
    in (theorem, selected_provenance) end

  val double_negation = Thm.CONJUNCT1 boolTheory.NOT_CLAUSES
  fun replay_not_not_elim prems =
    let
      val premise = expect_one_premise "not_not_elim" prems
      val result = boolSyntax.dest_neg (boolSyntax.dest_neg (Thm.concl premise))
    in
      Thm.EQ_MP (Thm.SPEC result double_negation) premise
    end

  fun replay_and_intro (premise_steps : replayed_step list) =
    let
      val prems = List.map
        step_theorem premise_steps
      fun construct theorems =
        case theorems of
          [] => raise ERR "and_intro" "expected CPC premises"
        | [premise] => premise
        | premise :: rest => Thm.CONJ premise (construct rest)
    in
      case premise_steps of
        [] => raise ERR "and_intro" "expected CPC premises"
      | [premise] => (step_theorem premise, step_provenance premise)
      | _ => (construct prems,
          ConjunctionProvenance (AndIntroConjunction,
            List.map step_provenance premise_steps))
    end

  fun replay_skolemize target (premise_steps : replayed_step list) =
    let
      val premise_step = expect_one_premise "skolemize" premise_steps
      val premise = step_theorem premise_step
      val quantified =
        case Lib.total boolSyntax.dest_neg (Thm.concl premise) of
          SOME term =>
            if boolSyntax.is_forall term then term
            else raise ERR "skolemize" "expected a negated universal premise"
        | NONE => raise ERR "skolemize" "expected a negated universal premise"
      val exact =
        case step_provenance premise_step of
          ApplicationProvenance
              ("not", [BinderBlockProvenance ("forall", size, body)]) =>
            SOME (size, body)
        | _ => NONE
      val sizes = CPC_ProofParser.cpc_skolem_block_sizes
        (Option.map #1 exact) quantified
      fun derive size = #prove
        (CPC_ProofParser.cpc_skolemization size quantified) premise
      val theorem =
        case sizes of
          [size] => derive size
        | first :: rest =>
            (case target () of
               NONE => derive first
             | SOME ({term, ...} : located_term) =>
                 let
                   val largest = Susp.delay (fn () => derive first)
                   fun candidate size =
                     if size = first then Susp.force largest else derive size
                   (* Use the remaining spine to prioritize the candidate.
                      Its checked conclusion still has to match. *)
                   val preferred =
                     case Lib.total boolSyntax.dest_neg term of
                       SOME body =>
                         CPC_ProofParser.cpc_forall_depth quantified -
                         CPC_ProofParser.cpc_forall_depth body
                     | NONE => first
                   val ordered = if preferred = first orelse
                       not (List.exists (fn size => size = preferred) rest)
                     then sizes
                     else preferred ::
                       List.filter (fn size => size <> preferred) sizes
                   fun select [] = Susp.force largest
                     | select (size :: remaining) =
                         let val result = candidate size
                         in
                           if CPC_ProofParser.same_cpc_term term
                             (Thm.concl result) then result
                           else select remaining
                         end
                 in select ordered end)
        | [] => raise ERR "skolemize" "expected a universal binder block"
      (* SELECT substitutes choice terms for the consumed source variables.
         Preserve every unaffected source constructor and binder boundary,
         but mark atomic leaves unavailable because provenance does not label
         which atoms were substituted.  In particular, a nested source
         forall remains available as the immediate block of a later premise. *)
      fun substituted_body root =
        let
          val memo = SmtPointerTable.new
            {hint = Word.fromInt o provenance_bucket, initial = 7,
             plateau = 4093}
          fun substituted provenance = SmtPointerTable.memo memo provenance
            (fn () => case provenance of
                AtomicProvenance => UnavailableProvenance
                  "atomic occurrence may contain a skolem substitution"
              | ParameterProvenance _ => provenance
              | ArithmeticReductionProvenance _ => provenance
              | ApplicationProvenance (head, operands) =>
                  ApplicationProvenance (head, List.map substituted operands)
              | BinderProvenance (head, body) =>
                  BinderProvenance (head, substituted body)
              | BinderBlockProvenance (head, size, body) =>
                  BinderBlockProvenance (head, size, substituted body)
              | EqualityProvenance (left, right) =>
                  EqualityProvenance (substituted left, substituted right)
              | ConjunctionProvenance (source, operands) =>
                  ConjunctionProvenance (source, List.map substituted operands)
              | UnavailableProvenance reason => UnavailableProvenance reason
              | AmbiguousProvenance reason => AmbiguousProvenance reason)
        in substituted root end
      val provenance =
        case exact of
          SOME (_, body) =>
            ApplicationProvenance ("not", [substituted_body body])
        | NONE => UnavailableProvenance
            "skolemize premise lacks source binder-block provenance"
    in
      exact_result provenance theorem
    end

  (* arith_mult_pos and arith_mult_neg conclude
     (k > 0 /\ a REL b) ==> k * a REL k * b, respectively
     (k < 0 /\ a REL b) ==> k * a REL' k * b with REL' the converse of REL.
     Instantiate the monotonicity of multiplication rather than search,
     which does not finish on large factor terms; [target] is the
     conclusion the rule states. *)
  fun derive_arith_mult_monotone negative target =
    let
      val (antecedent, _) = boolSyntax.dest_imp target
      val (sign_literal, relation) = boolSyntax.dest_conj antecedent
      val coefficient =
        if negative then #1 (arith_dest_less sign_literal)
        else #1 (arith_dest_greater sign_literal)
      val is_int = Term.type_of coefficient = intSyntax.int_ty
      val zero = arith_zero coefficient
      val greater = if is_int then integerTheory.INT_GT else realTheory.real_gt
      val geq = if is_int then integerTheory.INT_GE else realTheory.real_ge
      (* 0 < k ==> (k * a < k * b <=> a < b), and likewise for <=, or with
         k < 0 the converse on the right *)
      val (mono_less, mono_leq) =
        if not negative then
          if is_int then (integerTheory.INT_LT_MONO, integerTheory.INT_LE_MONO)
          else (realTheory.REAL_LT_LMUL, realTheory.REAL_LE_LMUL)
        else if not is_int then
          (realTheory.REAL_LT_LMUL_NEG, realTheory.REAL_LE_LMUL_NEG)
        else
          let
            val k = Term.genvar intSyntax.int_ty
            val a = Term.genvar intSyntax.int_ty
            val b = Term.genvar intSyntax.int_ty
            fun negated monotone =
              Thm.GENL [k, a, b] (Rewrite.PURE_REWRITE_RULE
                [integerTheory.INT_MUL_LNEG, integerTheory.INT_NEG_GT0,
                 integerTheory.INT_LT_NEG, integerTheory.INT_LE_NEG]
                (Drule.SPECL [intSyntax.mk_negated k, b, a] monotone))
          in
            (negated integerTheory.INT_LT_MONO,
             negated integerTheory.INT_LE_MONO)
          end
      val sign = Thm.ASSUME sign_literal
      val positive =
        if negative then sign
        else Thm.EQ_MP (Drule.SPECL [coefficient, zero] greater) sign
      val premise = Thm.ASSUME relation
      fun unfold definition (left, right) theorem =
        Thm.EQ_MP (Drule.SPECL [left, right] definition) theorem
      fun fold definition (left, right) theorem =
        Thm.EQ_MP (Thm.SYM (Drule.SPECL [left, right] definition)) theorem
      (* from x REL y, k * x REL k * y (or the converse when negative) *)
      fun scale monotone (x, y) theorem =
        let val (left, right) = if negative then (y, x) else (x, y)
        in
          Thm.EQ_MP (Thm.SYM (Thm.MP
            (Drule.SPECL [coefficient, left, right] monotone) positive))
            theorem
        end
      fun times term = arith_mult (coefficient, term)
      val result =
        case Lib.total boolSyntax.dest_eq relation of
          SOME _ => Thm.AP_TERM (Term.rator (times zero)) premise
        | NONE =>
        case Lib.total arith_dest_less relation of
          SOME (a, b) =>
            let val scaled = scale mono_less (a, b) premise
            in
              if negative then fold greater (times a, times b) scaled
              else scaled
            end
        | NONE =>
        case Lib.total arith_dest_leq relation of
          SOME (a, b) =>
            let val scaled = scale mono_leq (a, b) premise
            in
              if negative then fold geq (times a, times b) scaled
              else scaled
            end
        | NONE =>
        case Lib.total arith_dest_greater relation of
          SOME (a, b) =>
            let val scaled =
              scale mono_less (b, a) (unfold greater (a, b) premise)
            in
              if negative then scaled
              else fold greater (times a, times b) scaled
            end
        | NONE =>
            let
              val (a, b) = arith_dest_geq relation
              val scaled = scale mono_leq (b, a) (unfold geq (a, b) premise)
            in
              if negative then scaled
              else fold geq (times a, times b) scaled
            end
      val theorem = Thm.DISCH antecedent
        (Drule.PROVE_HYP (Thm.CONJUNCT1 (Thm.ASSUME antecedent))
          (Drule.PROVE_HYP (Thm.CONJUNCT2 (Thm.ASSUME antecedent)) result))
    in
      Thm.EQ_MP (Thm.ALPHA (Thm.concl theorem) target) theorem
    end

  fun replay_arith_mult_neg args =
    case args of
      [coefficient, equality] =>
        let
          datatype relation = Eq | Lt | Le | Gt | Ge
          val (relation, left, right) =
            (let val (left, right) = boolSyntax.dest_eq equality
             in (Eq, left, right) end
             handle Feedback.HOL_ERR _ =>
            let val (left, right) = arith_dest_less equality
             in (Lt, left, right) end
             handle Feedback.HOL_ERR _ =>
            let val (left, right) = arith_dest_leq equality
             in (Le, left, right) end
             handle Feedback.HOL_ERR _ =>
            let val (left, right) = arith_dest_greater equality
             in (Gt, left, right) end
             handle Feedback.HOL_ERR _ =>
            let val (left, right) = arith_dest_geq equality
             in (Ge, left, right) end
             handle Feedback.HOL_ERR _ =>
            raise ERR "arith_mult_neg"
              "expected relation (=, <, <=, >, or >=)")
          val product_left = arith_mult (coefficient, left)
          val product_right = arith_mult (coefficient, right)
          val result =
            case relation of
              Eq => boolSyntax.mk_eq (product_left, product_right)
            | Lt => arith_greater (product_left, product_right)
            | Le => arith_geq (product_left, product_right)
            | Gt => arith_less (product_left, product_right)
            | Ge => arith_leq (product_left, product_right)
          val target = boolSyntax.mk_imp
            (boolSyntax.mk_conj
             (arith_less (coefficient, arith_zero coefficient), equality),
             result)
        in
          derive_arith_mult_monotone true target
          handle Feedback.HOL_ERR _ => arith_prove target
        end
    | _ => raise ERR "arith_mult_neg"
      "expected a coefficient and an arithmetic relation"

  fun replay_arith_mult_pos args =
    case args of
      [coefficient, equality] =>
        let
          datatype relation = Eq | Lt | Le | Gt | Ge
          val (relation, left, right) =
            (let val (left, right) = boolSyntax.dest_eq equality
             in (Eq, left, right) end
             handle Feedback.HOL_ERR _ =>
            let val (left, right) = arith_dest_less equality
             in (Lt, left, right) end
             handle Feedback.HOL_ERR _ =>
            let val (left, right) = arith_dest_leq equality
             in (Le, left, right) end
             handle Feedback.HOL_ERR _ =>
            let val (left, right) = arith_dest_greater equality
             in (Gt, left, right) end
             handle Feedback.HOL_ERR _ =>
            let val (left, right) = arith_dest_geq equality
             in (Ge, left, right) end)
          val product_left = arith_mult (coefficient, left)
          val product_right = arith_mult (coefficient, right)
          val result =
            case relation of
              Eq => boolSyntax.mk_eq (product_left, product_right)
            | Lt => arith_less (product_left, product_right)
            | Le => arith_leq (product_left, product_right)
            | Gt => arith_greater (product_left, product_right)
            | Ge => arith_geq (product_left, product_right)
          val target = boolSyntax.mk_imp
            (boolSyntax.mk_conj
             (arith_greater (coefficient, arith_zero coefficient), equality),
             result)
        in
          derive_arith_mult_monotone false target
          handle Feedback.HOL_ERR _ => arith_prove target
        end
    | _ => raise ERR "arith_mult_pos"
      "expected a coefficient and a non-negative arithmetic literal"

  (* CPC uses this rule to establish the sign of a monomial from the signs
     of its factors: the first argument is a conjunction of literals
     x > 0, x < 0 or ~(x = 0) over the factors, and the conclusion is
     F ==> m > 0 or F ==> m < 0.  Derive it from the sign cases of a
     product rather than by arithmetic search, which does not finish on
     large factor terms; factors known only to be nonzero are split into
     their two signs, which must agree. *)
  datatype mult_sign = MultPositive of Thm.thm | MultNegative of Thm.thm

  fun derive_arith_mult_sign (positive_factors, product) =
    let
      val is_int = Term.type_of product = intSyntax.int_ty
      val _ = is_int orelse Term.type_of product = realSyntax.real_ty orelse
        raise ERR "arith_mult_sign" "expected an Int or Real monomial"
      val zero = arith_zero product
      val greater = if is_int then integerTheory.INT_GT else realTheory.real_gt
      val total = if is_int then integerTheory.INT_LT_TOTAL
        else realTheory.REAL_LT_TOTAL
      fun is_mult term =
        if is_int then intSyntax.is_mult term else realSyntax.is_mult term
      fun dest_mult term =
        if is_int then intSyntax.dest_mult term else realSyntax.dest_mult term
      (* The Real form of INT_MUL_SIGN_CASES, derived over fresh variables
         so that the rewrites cannot reach into the factors. *)
      val mul_sign_cases =
        if is_int then integerTheory.INT_MUL_SIGN_CASES
        else
          let
            val p = Term.genvar realSyntax.real_ty
            val q = Term.genvar realSyntax.real_ty
            val positive = Drule.SPECL [p, q] realTheory.REAL_MUL_POS_LT
            val negative = Rewrite.PURE_REWRITE_RULE
              [realTheory.REAL_MUL_RNEG, realTheory.REAL_NEG_GT0,
               realTheory.REAL_NEG_LT0]
              (Drule.SPECL [p, realSyntax.mk_negated q]
                realTheory.REAL_MUL_POS_LT)
          in Thm.GENL [p, q] (Thm.CONJ positive negative) end
      fun sign_cases (left, right) =
        Drule.SPECL [left, right] mul_sign_cases
      fun is_zero term = Term.aconv term zero
      (* Each conjunct is a literal about one factor. *)
      fun literal theorem =
        let val term = Thm.concl theorem in
          case Lib.total (boolSyntax.dest_eq o boolSyntax.dest_neg) term of
            SOME (factor, z) =>
              if is_zero z then (factor, NONE, SOME theorem)
              else raise ERR "arith_mult_sign" "unsupported literal"
          | NONE =>
          case Lib.total arith_dest_greater term of
            SOME (factor, z) =>
              if is_zero z then
                (factor, SOME (MultPositive
                  (Thm.EQ_MP (Drule.SPECL [factor, z] greater) theorem)), NONE)
              else if is_zero factor then
                (z, SOME (MultNegative
                  (Thm.EQ_MP (Drule.SPECL [factor, z] greater) theorem)), NONE)
              else raise ERR "arith_mult_sign" "unsupported literal"
          | NONE =>
          case Lib.total arith_dest_less term of
            SOME (factor, z) =>
              if is_zero z then (factor, SOME (MultNegative theorem), NONE)
              else if is_zero factor then
                (z, SOME (MultPositive theorem), NONE)
              else raise ERR "arith_mult_sign" "unsupported literal"
          | NONE => raise ERR "arith_mult_sign" "unsupported literal"
        end
      val literals = List.map literal
        (Drule.CONJUNCTS (Thm.ASSUME positive_factors))
      fun combine (left_sign, right_sign) =
        let
          fun parts (MultPositive theorem) = theorem
            | parts (MultNegative theorem) = theorem
          val left = parts left_sign
          val right = parts right_sign
          fun operand theorem =
            let val (l, r) = arith_dest_less (Thm.concl theorem)
            in if is_zero l then r else l end
          val cases = sign_cases (operand left, operand right)
          val both = Thm.CONJ left right
          fun choose equivalence first =
            let
              val (d1, d2) = boolSyntax.dest_disj
                (boolSyntax.rhs (Thm.concl equivalence))
              val disjunction =
                if first then Thm.DISJ1 both d2 else Thm.DISJ2 d1 both
            in Thm.EQ_MP (Thm.SYM equivalence) disjunction end
        in
          case (left_sign, right_sign) of
            (MultPositive _, MultPositive _) =>
              MultPositive (choose (Thm.CONJUNCT1 cases) true)
          | (MultNegative _, MultNegative _) =>
              MultPositive (choose (Thm.CONJUNCT1 cases) false)
          | (MultPositive _, MultNegative _) =>
              MultNegative (choose (Thm.CONJUNCT2 cases) true)
          | (MultNegative _, MultPositive _) =>
              MultNegative (choose (Thm.CONJUNCT2 cases) false)
        end
      fun sign_of signs term =
        case List.find (fn (factor, _) => Term.aconv factor term) signs of
          SOME (_, sign) => sign
        | NONE =>
            if is_mult term then
              let val (left, right) = dest_mult term
              in combine (sign_of signs left, sign_of signs right) end
            else raise ERR "arith_mult_sign"
              "monomial factor has no sign literal"
      (* Split every factor known only to be nonzero into its two signs. *)
      fun split signs nonzero =
        case nonzero of
          [] => sign_of signs product
        | (factor, theorem) :: rest =>
            let
              val negative_term = arith_less (factor, zero)
              val positive_term = arith_less (zero, factor)
              val choice = boolSyntax.mk_disj (negative_term, positive_term)
              val cases = Drule.SPECL [factor, zero] total
              val equal = boolSyntax.dest_disj (Thm.concl cases)
              val excluded = Drule.CONTR choice
                (Thm.MP (Thm.NOT_ELIM theorem) (Thm.ASSUME (#1 equal)))
              val nonzero_cases =
                Thm.DISJ_CASES cases excluded (Thm.ASSUME choice)
              val negative = split
                ((factor, MultNegative (Thm.ASSUME negative_term)) :: signs)
                rest
              val positive = split
                ((factor, MultPositive (Thm.ASSUME positive_term)) :: signs)
                rest
            in
              case (negative, positive) of
                (MultPositive n, MultPositive p) =>
                  MultPositive (Thm.DISJ_CASES nonzero_cases n p)
              | (MultNegative n, MultNegative p) =>
                  MultNegative (Thm.DISJ_CASES nonzero_cases n p)
              | _ => raise ERR "arith_mult_sign"
                  "a nonzero factor leaves the product's sign open"
            end
      val signs = List.mapPartial
        (fn (factor, sign, _) =>
          Option.map (fn sign => (factor, sign)) sign) literals
      (* How often [factor] is read as a factor of [term] by [sign_of]. *)
      fun occurrences factor term =
        if Term.aconv term factor then 1
        else if List.exists (fn (known, _) => Term.aconv known term) signs
        then 0
        else if is_mult term then
          let val (left, right) = dest_mult term
          in occurrences factor left + occurrences factor right end
        else 0
      (* The splits below build a proof for every assignment of signs, so
         split only the factors that occur in the product and have no sign
         literal, and give up before expanding when one occurs an odd number
         of times (its two signs would give opposite signs to the product). *)
      val nonzero = List.filter
        (fn (factor, _) =>
          occurrences factor product > 0 andalso
          not (List.exists (fn (known, _) => Term.aconv known factor) signs))
        (List.mapPartial
          (fn (factor, _, theorem) =>
            Option.map (fn theorem => (factor, theorem)) theorem) literals)
      val _ = List.all
        (fn (factor, _) => occurrences factor product mod 2 = 0) nonzero
        orelse raise ERR "arith_mult_sign"
          "a nonzero factor leaves the product's sign open"
      val result =
        case split signs nonzero of
          MultPositive theorem =>
            Thm.EQ_MP (Thm.SYM (Drule.SPECL [product, zero] greater)) theorem
        | MultNegative theorem => theorem
    in
      Thm.DISCH positive_factors result
    end

  (* No arithmetic-search fallback: when the sign cases cannot establish the
     sign, the product's sign is open. *)
  fun replay_arith_mult_sign args =
    case args of
      [positive_factors, product] =>
        derive_arith_mult_sign (positive_factors, product)
    | _ => raise ERR "arith_mult_sign"
      "expected a conjunction of positive factors and their product"

  fun replay_arith_trichotomy prems =
    let
      datatype relation = Eq | Lt | Le | Gt | Ge
      fun dest_relation tm =
        let val (left, right) = boolSyntax.dest_eq tm in (Eq, left, right) end
        handle Feedback.HOL_ERR _ =>
        let val (left, right) = arith_dest_less tm in (Lt, left, right) end
        handle Feedback.HOL_ERR _ =>
        let val (left, right) = arith_dest_leq tm in (Le, left, right) end
        handle Feedback.HOL_ERR _ =>
        let val (left, right) = arith_dest_greater tm in (Gt, left, right) end
        handle Feedback.HOL_ERR _ =>
        let val (left, right) = arith_dest_geq tm in (Ge, left, right) end
      fun negate_relation (Lt, left, right) = (Ge, left, right)
        | negate_relation (Le, left, right) = (Gt, left, right)
        | negate_relation (Gt, left, right) = (Le, left, right)
        | negate_relation (Ge, left, right) = (Lt, left, right)
        | negate_relation (Eq, _, _) =
            raise ERR "arith_trichotomy"
              "CPC arithmetic trichotomy does not accept a disequality literal"
      fun normalize_not tm =
        let
          fun strip parity term =
            (strip (not parity) (boolSyntax.dest_neg term)
             handle Feedback.HOL_ERR _ => (parity, term))
          val (negated, atom) = strip true tm
          val result = dest_relation atom
        in if negated then negate_relation result else result end
      fun relation_name Eq = "="
        | relation_name Lt = "<"
        | relation_name Le = "<="
        | relation_name Gt = ">"
        | relation_name Ge = ">="
      fun reverse_relation Eq = Eq
        | reverse_relation Lt = Gt
        | reverse_relation Le = Ge
        | reverse_relation Gt = Lt
        | reverse_relation Ge = Le
      fun conclusion (Eq, Lt, left, right) = arith_greater (left, right)
        | conclusion (Eq, Gt, left, right) = arith_less (left, right)
        | conclusion (Gt, Eq, left, right) = arith_less (left, right)
        | conclusion (Lt, Eq, left, right) = arith_greater (left, right)
        | conclusion (Ge, Le, left, right) = boolSyntax.mk_eq (left, right)
        | conclusion (Le, Ge, left, right) = boolSyntax.mk_eq (left, right)
        | conclusion (Gt, Lt, left, right) = boolSyntax.mk_eq (left, right)
        | conclusion (Lt, Gt, left, right) = boolSyntax.mk_eq (left, right)
        | conclusion (relation1, relation2, _, _) =
            raise ERR "arith_trichotomy"
              ("normalized CPC relations " ^ relation_name relation1 ^
               " and " ^ relation_name relation2 ^
               " do not form a supported trichotomy")
      val alias_rewrites = [integerTheory.INT_GE, realTheory.real_ge]
      fun normalize_aliases tm =
        boolSyntax.rhs (Thm.concl
          (Rewrite.PURE_REWRITE_CONV alias_rewrites tm))
        handle Conv.UNCHANGED => tm
      fun normalize_operand tm =
        let
          val aliased = boolSyntax.rhs
            (Thm.concl (SmtReplayCanon.cpc_term_canon_conv
              (normalize_aliases tm)))
        in
          boolSyntax.rhs (Thm.concl
            (SmtReplayCanon.arith_poly_norm_conversion aliased))
          handle Conv.UNCHANGED => aliased
               | Feedback.HOL_ERR _ => aliased
        end
      fun antisym left right left_le_right right_le_left =
        let
          val rule =
            if Lib.equal (Term.type_of left) intSyntax.int_ty then
              integerTheory.INT_LE_ANTISYM
            else realTheory.REAL_LE_ANTISYM
        in
          Thm.MP (Drule.SPECL [left, right] rule)
            (Thm.CONJ left_le_right right_le_left)
        end
    in
      case prems of
        [premise1, premise2] =>
          let
            val (relation1, left, right) = normalize_not (Thm.concl premise1)
            val (relation2_raw, a, b) =
              normalize_not (Thm.concl premise2)
            val order = SmtSkeletonProve.new_semantic_order ()
            fun same x y = order (x, a) = EQUAL andalso order (y, b) = EQUAL
            fun projected relation2 =
              prove_from_prems SmtArithProve.prove_projected_linear prems
                (conclusion (relation1, relation2, left, right))
            fun direct () =
              if same left right then projected relation2_raw
              else if same right left then
                projected (reverse_relation relation2_raw)
              else raise ERR "arith_trichotomy" "different source operands"
            fun normalized () =
              let
                val normalized_left = normalize_operand left
                val normalized_right = normalize_operand right
                val normalized_a = normalize_operand a
                val normalized_b = normalize_operand b
                val same_operands =
                  Term.aconv normalized_left normalized_a andalso
                  Term.aconv normalized_right normalized_b
                val reversed_operands =
                  Term.aconv normalized_left normalized_b andalso
                  Term.aconv normalized_right normalized_a
                val relation2 =
                  if reversed_operands then reverse_relation relation2_raw
                  else relation2_raw
                val premise1' =
                  Rewrite.PURE_REWRITE_RULE alias_rewrites premise1
                val premise2' =
                  Rewrite.PURE_REWRITE_RULE alias_rewrites premise2
                fun prove () = arith_prove_from_prems prems
                  (conclusion (relation1, relation2, left, right))
                fun ordered lower upper =
                  antisym (normalize_aliases left) (normalize_aliases right)
                    lower upper
                  handle Feedback.HOL_ERR _ => prove ()
              in
                if same_operands orelse reversed_operands then
                  (case (relation1, relation2) of
                     (Ge, Le) => ordered premise2' premise1'
                   | (Le, Ge) => ordered premise1' premise2'
                   | _ => prove ())
                else prove ()
              end
          in SmtResource.or_else direct normalized end
      | _ => raise ERR "arith_trichotomy" "expected two CPC premises"
    end

  (* cvc5's [int_tight_ub] and [int_tight_lb]: from [s < t], or [s > t],
     with an integer [s] and a literal [t], to the nearest integer bound on
     [s].  A real literal is compared with [real_of_int s].  [bound] takes
     the numerator and the positive denominator of [t]. *)
  fun replay_int_tight name (int_dest, int_law) (real_dest, real_law) bound
      prems =
    let
      val premise = expect_one_premise name prems
      val atom = Thm.concl premise
      val (s, t, law, real) =
        case Lib.total int_dest atom of
          SOME (s, t) => (s, t, int_law, false)
        | NONE =>
            let val (s, t) = real_dest atom
            in (intrealSyntax.dest_real_of_int s, t, real_law, true) end
      val value =
        if not real then (intSyntax.int_of_term t, Arbint.one)
        else if realSyntax.is_real_literal t then
          (realSyntax.int_of_term t, Arbint.one)
        else
          let val (numerator, denominator) = realSyntax.dest_div t
          in (realSyntax.int_of_term numerator,
              realSyntax.int_of_term denominator)
          end
      val law = Drule.SPECL [s, t, intSyntax.term_of_int (bound value)] law
      val side = #2 (boolSyntax.dest_conj
        (#1 (boolSyntax.dest_imp (Thm.concl law))))
      val side_conv =
        if real then
          Conv.THENC
            (Rewrite.PURE_REWRITE_CONV [intrealTheory.real_of_int_num,
               intrealTheory.real_of_int_neg],
             SmtReplayCanon.ground_evaluate_conv)
        else SmtReplayCanon.ground_evaluate_conv
    in
      Thm.MP law (Thm.CONJ premise (Drule.EQT_ELIM (side_conv side)))
    end

  val replay_int_tight_ub = replay_int_tight "int_tight_ub"
    (intSyntax.dest_less, HolSmtTheory.smt_int_tight_ub)
    (realSyntax.dest_less, HolSmtTheory.smt_real_int_tight_ub)
    (fn (n, d) => Arbint.div (Arbint.- (n, Arbint.one), d))

  val replay_int_tight_lb = replay_int_tight "int_tight_lb"
    (intSyntax.dest_greater, HolSmtTheory.smt_int_tight_lb)
    (realSyntax.dest_greater, HolSmtTheory.smt_real_int_tight_lb)
    (fn (n, d) => Arbint.+ (Arbint.div (n, d), Arbint.one))

  local
    datatype reduction_shape = ReductionLeaf
      | ReductionPair of reduction_shape * reduction_shape

    fun reduction_provenance ReductionLeaf term =
          conjunction_free_semantic_provenance
            "arith_reduction operand contains a conjunction" term
      | reduction_provenance (ReductionPair (left_shape, right_shape)) term =
          let val (left, right) = boolSyntax.dest_conj term
          in ConjunctionProvenance (ArithReductionConjunction,
               [reduction_provenance left_shape left,
                reduction_provenance right_shape right]) end

    fun specialise theorem =
      let val law as (variables, _) = Library.specialised_law theorem
      in fn (_, operands, _, _) =>
        if List.length operands = List.length variables then
          Library.law_specl law operands
        else raise ERR "arith_reduction" "wrong number of operands"
      end

    fun reflexive (term, _, _, _) = Thm.REFL term
    fun pair left right input = Thm.CONJ (left input) (right input)

    (* Literal divisors use the unconditional bounds for their sign. *)
    val divisor_bounds =
      [(SOME GREATER, specialise HolSmtTheory.smt_ediv_total_bounds_pos),
       (SOME LESS, specialise HolSmtTheory.smt_ediv_total_bounds_neg),
       (NONE, specialise HolSmtTheory.smt_ediv_total_bounds)]

    (* The source occurrence distinguishes a numeral from a unary minus
       application with the same HOL image. A stated reduction can supply
       the missing shape when the argument has no occurrence metadata. *)
    fun literal_divisor provenance target =
      let
        fun stated_literal () =
          case target () of
            SOME ({term, ...} : located_term) =>
              (case Lib.total boolSyntax.dest_conj term of
                 SOME (_, bounds) =>
                   (case Lib.total boolSyntax.dest_conj bounds of
                      SOME (lower, _) => not (boolSyntax.is_imp lower)
                    | NONE => false)
               | NONE => false)
          | NONE => false
      in
        case provenance of
          ArithmeticReductionProvenance IntegerNumeralDivisor => true
        | ArithmeticReductionProvenance IntegerExpressionDivisor => false
        | _ => stated_literal ()
      end

    fun integer_bounds (input as (_, operands, provenance, target)) =
      case operands of
        [_, divisor] =>
          let
            val sign = if intSyntax.is_int_literal divisor andalso
                            literal_divisor provenance target then
                SOME (Arbint.compare
                  (intSyntax.int_of_term divisor, Arbint.zero))
              else NONE
            val bounds = case List.find (fn (kind, _) => kind = sign)
                           divisor_bounds of
                SOME (_, prove) => prove input
              | NONE => raise ERR "arith_reduction"
                  "total integer reduction has a literal zero divisor"
          in case sign of
               NONE => bounds
             | SOME _ =>
                 let val guard = #1 (boolSyntax.dest_imp (Thm.concl bounds))
                 in Thm.MP bounds (Drule.EQT_ELIM
                      (SmtReplayCanon.ground_evaluate_conv guard)) end
          end
      | _ => raise ERR "arith_reduction" "expected two integer operands"

    val real_division = specialise HolSmtTheory.smt_rdiv_reduction
    val integer_divisor = specialise
      HolSmtTheory.smt_rdiv_integer_divisor_reduction

    (* The by-zero witness always takes the elaborated real numerator.
       The denominator's zero test uses its original sort. *)
    fun real_division_reduction
        (input as (term, operands, provenance, target)) =
      case (operands, provenance) of
        ([numerator, denominator],
         ArithmeticReductionProvenance
           (RealDivisionOperands (_, ReductionInt))) =>
          integer_divisor (term,
            [numerator, intrealSyntax.dest_real_of_int denominator],
            provenance, target)
      | _ => real_division input

    val log2_bounds = specialise (Conv.CONV_RULE
      (Conv.TOP_DEPTH_CONV PairedLambda.GEN_LET_CONV)
      HolSmtTheory.smt_int_log2_bounds)

    fun constant theory name = Term.prim_mk_const {Thy = theory, Name = name}
    val leaf = ReductionLeaf
    val leaves = ReductionPair (leaf, leaf)
    val bounded = ReductionPair (leaf, leaves)
    val table =
      [(intrealSyntax.INT_FLOOR_tm, bounded,
        pair reflexive (specialise HolSmtTheory.int_floor_remainder_bounds)),
       (intrealSyntax.is_int_tm, bounded,
        specialise HolSmtTheory.smt_is_int_reduction),
       (intSyntax.absval_tm, leaf, specialise integerTheory.INT_ABS),
       (realSyntax.absval_tm, leaf,
        specialise HolSmtTheory.smt_real_abs_reduction),
       (constant "HolSmt" "smt_int_log2", bounded, pair reflexive log2_bounds),
       (constant "integer" "ediv", leaf,
        specialise HolSmtTheory.smt_ediv_reduction),
       (constant "integer" "emod", leaf,
        specialise HolSmtTheory.smt_emod_reduction),
       (constant "HolSmt" "smt_rdiv", leaf, real_division_reduction),
       (constant "HolSmt" "smt_ediv_total", bounded,
        pair reflexive integer_bounds),
       (constant "HolSmt" "smt_emod_total", bounded,
        pair (specialise HolSmtTheory.smt_emod_total_ediv) integer_bounds),
       (realSyntax.div_tm, leaves,
        pair reflexive (specialise realTheory.REAL_DIV_LMUL))]
  in
    fun replay_arith_reduction target located_args =
      let
        val {term, provenance} = expect_one_arg "arith_reduction" located_args
        val (head, operands) = boolSyntax.strip_comb term
      in
        case List.find (fn (operator, _, _) => Term.same_const head operator)
               table of
          SOME (_, shape, prove) =>
            let val theorem = prove (term, operands, provenance, target)
            in (theorem, reduction_provenance shape (Thm.concl theorem)) end
        | NONE => raise ERR "arith_reduction"
            ("unsupported arithmetic reduction head " ^
             Library.term_to_string head)
      end
  end

  (* cvc5's modus_ponens: the premises F1 and F1 ==> F2, in this order *)
  fun replay_modus_ponens prems =
    case prems of
      [proposition, implication] =>
        (Thm.MP implication proposition
         handle Feedback.HOL_ERR _ => raise ERR "modus_ponens"
           ("the premise is not the antecedent; premise=" ^
            Library.term_to_string (Thm.concl proposition) ^
            "; implication=" ^
            Library.term_to_string (Thm.concl implication)))
    | _ => raise ERR "modus_ponens" "expected two CPC premises"

  fun replay_arith_sum_ub prems =
    let
      fun equality_as_leq premise left right =
        let
          val reflexive_target = arith_leq (left, left)
          val (leq_const, _) = boolSyntax.strip_comb reflexive_target
          val reflexive =
            Drule.ISPEC left integerTheory.INT_LE_REFL
            handle Feedback.HOL_ERR _ =>
              Drule.ISPEC left realTheory.REAL_LE_REFL
          val transported = Thm.AP_TERM
            (Term.mk_comb (leq_const, left)) premise
        in
          Thm.EQ_MP transported reflexive
        end
      fun dest_bound premise =
        (let val (left, right) = arith_dest_less (Thm.concl premise)
         in (true, left, right, premise) end
        handle Feedback.HOL_ERR _ =>
          let val (left, right) = arith_dest_leq (Thm.concl premise)
           in (false, left, right, premise) end
           handle Feedback.HOL_ERR _ =>
             let val (left, right) = boolSyntax.dest_eq (Thm.concl premise)
             in (false, left, right,
               equality_as_leq premise left right) end)
      fun add_bounds ((left_strict, left_lhs, left_rhs, left_thm),
                      (right_strict, right_lhs, right_rhs, right_thm)) =
        let
          val int_rule =
            case (left_strict, right_strict) of
              (true, true) => integerTheory.INT_LT_ADD2
            | (false, true) => integerTheory.INT_LET_ADD2
            | (true, false) => integerTheory.INT_LTE_ADD2
            | (false, false) => integerTheory.INT_LE_ADD2
          val real_rule =
            case (left_strict, right_strict) of
              (true, true) => realTheory.REAL_LT_ADD2
            | (false, true) => realTheory.REAL_LET_ADD2
            | (true, false) => realTheory.REAL_LTE_ADD2
            | (false, false) => realTheory.REAL_LE_ADD2
          val rule =
            if Lib.equal (Term.type_of left_lhs) intSyntax.int_ty then int_rule
            else real_rule
          val combined = Thm.MP
            (Drule.SPECL [left_lhs, left_rhs, right_lhs, right_rhs] rule)
            (Thm.CONJ left_thm right_thm)
          val (combined_lhs, combined_rhs) =
            if left_strict orelse right_strict then
              arith_dest_less (Thm.concl combined)
            else arith_dest_leq (Thm.concl combined)
        in
          (left_strict orelse right_strict,
           combined_lhs, combined_rhs, combined)
        end
      val bounds = List.map dest_bound prems
      val (_, _, _, result) =
        case bounds of
          first :: rest => List.foldl
            (fn (next, accumulated) => add_bounds (accumulated, next))
            first rest
        | [] => raise ERR "arith_sum_ub" "expected CPC premises"
    in result end

  fun replay_arith_rel prems args =
    let
      val target = expect_one_arg "arith_poly_norm_rel" args
      fun matches predicate =
        predicate target orelse List.exists (predicate o Thm.concl) prems
      fun ordinary () =
        (if matches (SmtResource.contains intrealSyntax.is_real_of_int) then
           profile "CPC(arith_rel:fragment/cast)"
             (prove_from_prems SmtArithProve.prove_cast_linear prems) target
         else
           profile "CPC(arith_rel:fragment/plain)"
             (arith_prove_from_prems prems) target)
        handle error as Feedback.HOL_ERR general_error =>
          if SmtResource.is_limit general_error then raise error
          else raise ERR "arith_poly_norm_rel"
            ("general linear arithmetic reconstruction failed for target " ^
             Library.term_to_string target ^ "; premises=" ^
             String.concatWith ", "
               (List.map (Library.term_to_string o Thm.concl) prems) ^
             "; underlying error=" ^ Feedback.message_of general_error)
      (* The enclosing replay step already reports a quantified decline.
         Its diagnostic need not open the original binders to render them. *)
      fun general () =
        if matches Library.has_quantifier then
          profile "CPC(arith_rel:fragment/quantified)"
            (prove_from_prems SmtArithProve.prove_quantified_linear prems)
            target
        else ordinary ()
      val () = profile_event
        ("CPC(arith_rel:premises=" ^ Int.toString (List.length prems) ^ ")")
    in profile "CPC(rung:arith_rel/general)" general () end

  fun prove_distinct_value admit =
    profile "CPC(rung:datatype/prove)"
      (SmtDatatypeProve.datatype_prove_with_admission admit)

  fun replay_datatype admit args =
    case args of
      [left, right] =>
        prove_distinct_value admit (boolSyntax.mk_neg (boolSyntax.mk_eq
          (left, right)))
    | _ => raise ERR "datatype" "expected two constructor values"

  fun replay_dt_split_with_admission admit args =
    case args of
      [scrutinee] =>
        let val target =
              SmtDatatypeProve.datatype_split_target admit scrutinee
        in profile "CPC(rung:datatype/split)"
          (SmtDatatypeProve.datatype_prove_with_admission admit) target end
    | _ => raise ERR "dt_split" "expected one datatype scrutinee"

  fun replay_datatype_eq admit args =
    profile "CPC(rung:datatype/prove_eq)"
      (SmtDatatypeProve.datatype_prove_with_admission admit)
      (expect_one_arg "datatype_eq" args)

  fun replay_dt_cycle admit args =
    profile "CPC(rung:datatype/cycle)"
      (SmtDatatypeProve.acyclicity_prove_with_admission admit)
      (expect_one_arg "dt_cycle" args)

  (* Only the disjunction half is needed, at a fixed Boolean type. *)
  val deny_disjunction =
    let
      val (parameters, law) = Library.specialised_law boolTheory.DE_MORGAN_THM
      val split = Thm.CONJUNCT2 law
    in fn operands => Thm.INST (ListPair.mapEq
      (fn (variable, term) => {redex = variable, residue = term})
      (parameters, operands)) split end

  (* Refute exactly the recorded clause occurrences. A disjunction may
     be one literal in one clause and part of the clause spine in another. *)
  fun refute_chain prems pivots target target_literals =
    let
      val literals = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4,
         initial = 1, plateau = 4093}
      fun refute_literal theorem =
        let val term = Thm.concl theorem in
          if Term.aconv term boolSyntax.F then theorem
          else case satCommonTools.dest_negation term of
              SOME atom => Thm.MP theorem (Thm.ASSUME atom)
            | NONE => Thm.MP (Thm.ASSUME (boolSyntax.mk_neg term)) theorem
        end
      fun refute [] theorem = theorem
        | refute [_] theorem = refute_literal theorem
        | refute (left :: rest) theorem =
            let
              val right = #2 (boolSyntax.dest_disj (Thm.concl theorem))
              val branch = SmtPointerTable.memo literals left
                (fn () => refute_literal (Thm.ASSUME left))
            in Thm.DISJ_CASES theorem branch
                 (refute rest (Thm.ASSUME right)) end

      fun premise_proof (theorem, saved, view) =
        let
          fun build () =
            let val entry = refute view theorem
            in saved := SOME (entry, view); entry end
        in case !saved of
             SOME (proof, old) =>
               if Portable.pointer_eq (old, view) orelse
                  ListPair.allEq (fn (l, r) => Library.same_term l r)
                    (old, view) then proof
               else build ()
           | NONE => build ()
        end

      (* The polarity selects which premise supplies the refutation of
         the original pivot and which supplies the refutation of its negation. *)
      fun resolve atom positive negative =
        let
          val proved = case satCommonTools.dest_negation atom of
              SOME body => Thm.NOT_INTRO (Thm.DISCH body positive)
            | NONE => Thm.CCONTR atom positive
        in Thm.MP (Thm.DISCH atom negative) proved end
      fun step (premise, {positive, atom} : SmtClause.pivot, current) =
        let val next = premise_proof premise in
          if positive then resolve atom current next
          else resolve atom next current
        end
      val contradiction = ListPair.foldlEq step
        (premise_proof (List.hd prems)) (List.tl prems, pivots)
      fun deny_literal term proof result =
        let val fact = case satCommonTools.dest_negation term of
            SOME atom => Thm.EQ_MP (Thm.SPEC atom double_negation) proof
          | NONE => proof
        in Drule.PROVE_HYP fact result end
      fun deny [] _ _ result = result
        | deny [_] term proof result = deny_literal term proof result
        | deny (_ :: rest) term proof result =
            let
              val (left, right) = boolSyntax.dest_disj term
              val both = Thm.EQ_MP (deny_disjunction [left, right]) proof
            in deny rest right (Thm.CONJUNCT2 both)
                 (deny_literal left (Thm.CONJUNCT1 both) result) end
      val supported = case target_literals of
          [] => contradiction
        | [literal] =>
            if boolSyntax.is_neg literal then
              deny_literal literal (Thm.ASSUME (boolSyntax.mk_neg target))
                contradiction
            else contradiction
        | _ => deny target_literals target
                 (Thm.ASSUME (boolSyntax.mk_neg target)) contradiction
      val result = Thm.CCONTR target supported
      fun allowed () = List.foldl (fn ((th, _, _), hyps) =>
        HOLset.union (Thm.hypset th, hyps)) Term.empty_tmset prems
    in
      if HOLset.isEmpty (Thm.hypset result) orelse
         HOLset.isSubset (Thm.hypset result, allowed ()) then result
      else raise ERR "resolution" ("unmatched literal in pivot chain: " ^
        Library.term_to_string
          (hd (HOLset.listItems (HOLset.difference
            (Thm.hypset result, allowed ())))))
    end

  fun replay_string admit state name prems args =
    let
      fun same_const thy name tm =
        case Lib.total Term.dest_thy_const tm of
          SOME {Thy, Name, ...} => Thy = thy andalso Name = name
        | NONE => false
      fun binary_app thy name left right = Term.list_mk_comb
        (Term.prim_mk_const {Thy = thy, Name = name}, [left, right])
      fun smt_in_re string regex =
        binary_app "smtstring" "smt_in_re" string regex
      fun concat_strings [] = raise ERR "string"
            "re_unfold_pos produced no components"
        | concat_strings [only] = only
        | concat_strings (first :: rest) =
            binary_app "smtstring" "smtstr_concat" first
              (concat_strings rest)
      fun concat_regexps [] = raise ERR "string"
            "re_unfold_pos produced no regular expressions"
        | concat_regexps [only] = only
        | concat_regexps (first :: rest) =
            binary_app "smtstring" "reglan_concat" first
              (concat_regexps rest)
      fun binary_congruence operator left right =
        Thm.MK_COMB (Thm.MK_COMB (Thm.REFL operator, left), right)
      (* Expose only the selected edge of an outer associative spine.  The
         selected term is an explicit stopping point, even when it is itself
         headed by the same operator, so opaque nested operands are never
         rewritten. *)
      fun outer_edge_decomposition operator dest mk assoc empty
          nil_left nil_right from_end whole selected =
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
                  "concat_unify selected term is not on the outer edge"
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
      (* Prove semantic right-canonicalization against the parser's exact
         desired component list.  A singleton alpha-match is an opaque stop,
         even when that component is concat-headed.  Otherwise, backtrack
         over nonempty desired-list partitions matching the original root. *)
      fun regex_components_right_canonical dest mk whole desired =
        let
          val smtstr_type = Type.mk_thy_type
            {Thy = "smtstring", Tyop = "smtstr", Args = []}
          fun fold [term] = term
            | fold (term :: rest) = mk (term, fold rest)
            | fold [] = raise ERR "string" "empty outer concat spine"
          fun language_refl regex =
            let
              val string = Term.variant (Term.free_vars regex)
                (Term.mk_var ("outer_regex_string", smtstr_type))
            in
              Thm.GEN string (Thm.REFL (smt_in_re string regex))
            end
          fun language_trans first second =
            let
              val string = Term.variant
                (Term.free_vars (Thm.concl first) @
                 Term.free_vars (Thm.concl second))
                (Term.mk_var ("outer_regex_string", smtstr_type))
            in
              Thm.GEN string (Thm.TRANS
                (Thm.SPEC string first) (Thm.SPEC string second))
            end
          fun language_congruence left left' right right'
              left_theorem right_theorem =
            Thm.MP (Drule.SPECL [left, left', right, right']
              smtstringTheory.smt_in_re_concat_language_cong)
              (Thm.CONJ left_theorem right_theorem)
          fun merge (left :: []) right =
                language_refl (mk (left, fold right))
            | merge (left :: rest) right =
                let
                  val tail = merge rest right
                  val reassociate = Drule.SPECL
                    [left, fold rest, fold right]
                    smtstringTheory.smt_in_re_concat_assoc_all
                  val congruence = language_congruence
                    left left (mk (fold rest, fold right))
                    (fold (rest @ right)) (language_refl left) tail
                in
                  language_trans reassociate congruence
                end
            | merge [] _ = raise ERR "string" "empty outer concat spine"
          fun prove term [only] =
                if Term.aconv term only then SOME (language_refl term)
                else NONE
            | prove _ [] = NONE
            | prove term components =
                (case Lib.total dest term of
                   NONE => NONE
                 | SOME (left, right) =>
                     let
                       fun try [] = NONE
                         | try (position :: positions) =
                             let
                               val lefts = List.take
                                 (components, position)
                               val rights = List.drop
                                 (components, position)
                             in
                               case (prove left lefts,
                                     prove right rights) of
                                 (SOME left_theorem,
                                  SOME right_theorem) =>
                                   let
                                     val congruence = language_congruence
                                       left (fold lefts) right (fold rights)
                                       left_theorem right_theorem
                                     val merged = merge lefts rights
                                   in
                                     SOME (language_trans congruence merged)
                                   end
                               | _ => try positions
                             end
                       val positions = List.tabulate
                         (List.length components - 1, fn index => index + 1)
                     in
                       try positions
                     end)
        in
          case prove whole desired of
            SOME theorem => theorem
          | NONE => raise ERR "string"
              "re_unfold_pos regex does not match parser component spine"
        end
      fun empty_string () = Term.mk_comb
        (Term.prim_mk_const {Thy = "smtstring", Name = "SmtStr"},
         listSyntax.mk_nil numSyntax.num)
      fun concat_unify_target () =
        case prems of
          [_, length_equality] =>
            let
              fun length_argument side tm =
                case boolSyntax.strip_comb tm of
                  (head, [argument]) =>
                    if same_const "smtstring" "smtstr_len" head then
                      argument
                    else if Term.aconv head intSyntax.int_injection then
                      (case Lib.total listSyntax.dest_length argument of
                         SOME sequence => sequence
                       | NONE => raise ERR "string"
                           ("concat_unify " ^ side ^
                            " term is not a sequence length"))
                    else raise ERR "string"
                      ("concat_unify " ^ side ^ " term is not a length")
                | _ => raise ERR "string"
                    ("concat_unify " ^ side ^ " length is not unary")
              val (left_length, right_length) =
                boolSyntax.dest_eq (Thm.concl length_equality)
              val left = length_argument "left" left_length
              val right = length_argument "right" right_length
            in
              boolSyntax.mk_eq (left, right)
            end
        | _ => raise ERR "string"
            "concat_unify expects equality and length premises"
      fun re_unfold_pos_target () =
        case prems of
          [membership] =>
            let
              val (head, membership_args) =
                boolSyntax.strip_comb (Thm.concl membership)
              val (string, regex) =
                case membership_args of
                  [string, regex] =>
                    if same_const "smtstring" "smt_in_re" head then
                      (string, regex)
                    else raise ERR "string"
                      "re_unfold_pos premise is not membership"
                | _ => raise ERR "string"
                    "re_unfold_pos premise is not binary membership"
              fun decomposition decomposition_regex =
                let
                  val components =
                    CPC_ProofParser.cpc_re_unfold_pos_regexps
                      decomposition_regex
                  fun component (component_regex, index) =
                    case boolSyntax.strip_comb component_regex of
                      (to_re, [literal]) =>
                        if same_const "smtstring" "reglan_to_re" to_re then
                          (literal, NONE)
                        else
                          let
                            val index = intSyntax.term_of_int
                              (Arbint.fromInt index)
                            val skolem =
                              CPC_ProofParser.cpc_re_unfold_pos_component
                                string decomposition_regex index
                          in
                            (skolem, SOME
                              (smt_in_re skolem component_regex))
                          end
                    | _ =>
                        let
                          val index = intSyntax.term_of_int
                            (Arbint.fromInt index)
                          val skolem =
                            CPC_ProofParser.cpc_re_unfold_pos_component
                              string decomposition_regex index
                        in
                          (skolem, SOME
                            (smt_in_re skolem component_regex))
                        end
                  val indexed = ListPair.zip
                    (components, List.tabulate
                      (List.length components, Lib.I))
                  val decomposed = List.map component indexed
                  val strings = List.map Lib.fst decomposed
                  val equality = boolSyntax.mk_eq
                    (string, concat_strings strings)
                in
                  (strings, equality, List.mapPartial Lib.snd decomposed)
                end
            in
              case boolSyntax.strip_comb regex of
                (star, [body]) =>
                  if same_const "smtstring" "reglan_star" star then
                    let
                      val expanded = concat_regexps [body, regex, body]
                      val (strings, equality, memberships) =
                        decomposition expanded
                      val decomposition = boolSyntax.list_mk_conj
                        (equality :: memberships)
                      val first = List.hd strings
                      val last = List.last strings
                      val nonempty = fn component => boolSyntax.mk_neg
                        (boolSyntax.mk_eq (component, empty_string ()))
                    in
                      boolSyntax.list_mk_disj
                        [boolSyntax.mk_eq (string, empty_string ()),
                         smt_in_re string body,
                         boolSyntax.list_mk_conj
                           [decomposition, nonempty first, nonempty last]]
                    end
                  else raise ERR "string"
                    "re_unfold_pos expects star or concatenation membership"
              | (concat, [_, _]) =>
                  if same_const "smtstring" "reglan_concat" concat then
                    let
                      val (_, equality, memberships) = decomposition regex
                    in
                      boolSyntax.list_mk_conj (equality :: memberships)
                    end
                  else raise ERR "string"
                    "re_unfold_pos expects star or concatenation membership"
              | _ => raise ERR "string"
                  "re_unfold_pos expects star or concatenation membership"
            end
        | _ => raise ERR "string" "re_unfold_pos expects one premise"
      fun is_empty_string tm =
        case boolSyntax.strip_comb tm of
          (head, [chars]) =>
            (case Lib.total Term.dest_thy_const head of
               SOME {Thy, Name, ...} =>
                 Thy = "smtstring" andalso Name = "SmtStr" andalso
                 listSyntax.is_nil chars
             | NONE => false)
        | _ => false
      (* [str.substr], or [seq.extract] on another sequence. *)
      fun substring_reduction_theorem substring =
        let
          fun unsupported () = raise ERR "string_reduction"
            "expected a substring argument"
          val (head, operands) = boolSyntax.strip_comb substring
        in
          case operands of
            [sequence, start, count] =>
              let
                val sequence_ty = Term.type_of sequence
                val theorem =
                  if same_const "smtstring" "smtstr_substr" head then
                    smtstringTheory.smtstr_substr_reduction
                  else if same_const "HolSmt" "smt_seq_extract" head then
                    Thm.INST_TYPE
                      [{redex = Type.alpha,
                        residue = listSyntax.dest_list_type sequence_ty}]
                      HolSmtTheory.smt_seq_extract_reduction
                  else unsupported ()
              in
                observed_inst
                  [{redex = Term.mk_var ("s", sequence_ty),
                    residue = sequence},
                   {redex = Term.mk_var ("i", intSyntax.int_ty),
                    residue = start},
                   {redex = Term.mk_var ("n", intSyntax.int_ty),
                    residue = count}]
                  theorem
              end
          | _ => unsupported ()
        end
      fun instantiate_exact theorem target =
        let val generic = Drule.SPEC_ALL theorem in
          Drule.INST_TY_TERM
            (Term.match_term (Thm.concl generic) target) generic
        end
      fun fixed_regex_length_theorem string regex =
        let
          fun membership string regex = smt_in_re string regex
          fun implication length = boolSyntax.mk_imp
            (membership string regex,
             boolSyntax.mk_eq
               (Term.mk_comb
                  (Term.prim_mk_const
                    {Thy = "smtstring", Name = "smtstr_len"}, string),
                length))
          val (head, operands) = boolSyntax.strip_comb regex
        in
          if same_const "smtstring" "reglan_range" head then
            instantiate_exact smtstringTheory.smt_in_re_range_length
              (implication (intSyntax.mk_injected
                (numSyntax.mk_numeral Arbnum.one)))
          else if same_const "smtstring" "reglan_allchar" head andalso
                  List.null operands then
            instantiate_exact
              (Drule.iffLR smtstringTheory.smt_in_re_allchar_len)
              (implication (intSyntax.mk_injected
                (numSyntax.mk_numeral Arbnum.one)))
          else if same_const "smtstring" "reglan_to_re" head then
            (case operands of
               [literal] => instantiate_exact
                 smtstringTheory.smt_in_re_to_re_length
                 (implication (Term.mk_comb
                   (Term.prim_mk_const
                     {Thy = "smtstring", Name = "smtstr_len"}, literal)))
             | _ => raise ERR "string_eager_reduction"
                 "str.to_re has wrong arity")
          else if same_const "smtstring" "reglan_concat" head then
            (case operands of
               [left, right] =>
                 let
                   val smtstr_type = Type.mk_thy_type
                     {Thy = "smtstring", Tyop = "smtstr", Args = []}
                   val left_string = Term.variant
                     (Term.free_vars regex @ Term.free_vars string)
                     (Term.mk_var ("fixed_left", smtstr_type))
                   val right_string = Term.variant
                     (left_string :: Term.free_vars regex @
                      Term.free_vars string)
                     (Term.mk_var ("fixed_right", smtstr_type))
                   val left_theorem = Thm.GEN left_string
                     (fixed_regex_length_theorem left_string left)
                   val right_theorem = Thm.GEN right_string
                     (fixed_regex_length_theorem right_string right)
                   val (_, left_result) = boolSyntax.dest_imp
                     (Thm.concl (Thm.SPEC left_string left_theorem))
                   val (_, left_length) = boolSyntax.dest_eq left_result
                   val (_, right_result) = boolSyntax.dest_imp
                     (Thm.concl (Thm.SPEC right_string right_theorem))
                   val (_, right_length) = boolSyntax.dest_eq right_result
                   val target = implication
                     (intSyntax.mk_plus (left_length, right_length))
                   val premise = Thm.CONJ left_theorem right_theorem
                   val generic = Drule.SPEC_ALL
                     smtstringTheory.smt_in_re_concat_fixed_length
                   val specialized = Drule.INST_TY_TERM
                     (Term.match_term (Thm.concl generic)
                       (boolSyntax.mk_imp (Thm.concl premise, target)))
                     generic
                 in Thm.MP specialized premise end
             | _ => raise ERR "string_eager_reduction"
                 "re.++ has wrong arity")
          else raise ERR "string_eager_reduction"
            "regular expression has no checked fixed-length schema"
        end
      fun string_eager_reduction_theorem argument =
        case boolSyntax.strip_comb argument of
          (head, [string, regex]) =>
            if same_const "smtstring" "smt_in_re" head then
              fixed_regex_length_theorem string regex
            else raise ERR "string_eager_reduction"
              "argument is not regular-expression membership"
        | (head, [string]) =>
            if same_const "smtstring" "smtstr_to_code" head then
              let
                (* CPC spells the lower bound as (>= (str.to_code s) 0). *)
                val generic = Rewrite.PURE_REWRITE_RULE
                  [Conv.GSYM integerTheory.INT_GE]
                  (Drule.SPEC_ALL smtstringTheory.smtstr_to_code_eager_reduction)
                val variable = Lib.singleton_of_list
                  (Term.free_vars (Thm.concl generic))
              in
                observed_inst [{redex = variable, residue = string}] generic
              end
            else raise ERR "string_eager_reduction"
              "unary argument has no checked eager-reduction schema"
        | _ => raise ERR "string_eager_reduction"
            "argument has no checked eager-reduction schema"
      fun string_length_pos_theorem string =
        let
          val generic = Drule.SPEC_ALL
            (if is_smtstr_type (Term.type_of string) then
               smtstringTheory.smtstr_length_positive_split
             else
               Thm.INST_TYPE
                 [{redex = Type.alpha, residue =
                     listSyntax.dest_list_type (Term.type_of string)}]
                 HolSmtTheory.smt_seq_length_positive_split)
          val variable = Lib.singleton_of_list (Term.free_vars
            (Thm.concl generic))
        in
          observed_inst [{redex = variable, residue = string}] generic
        end
      fun inferred_target () =
        case (name, args) of
          ("concat_unify", [_]) => concat_unify_target ()
        | ("re_unfold_pos", []) => re_unfold_pos_target ()
        | ("string_reduction", [substring]) =>
            Thm.concl (substring_reduction_theorem substring)
        | ("string_eager_reduction", [argument]) =>
            Thm.concl (string_eager_reduction_theorem argument)
        | ("string_length_pos", [string]) =>
            Thm.concl (string_length_pos_theorem string)
        | ("str-len-concat-rec", [left, right, empty]) =>
            if listSyntax.is_nil empty orelse is_empty_string empty then
              if is_smtstr_type (Term.type_of left) then
                Thm.concl (Drule.SPECL [left, right]
                  smtstringTheory.smtstr_len_concat)
              else
                let
                  fun length sequence = Term.mk_comb
                    (intSyntax.int_injection, listSyntax.mk_length sequence)
                in
                  boolSyntax.mk_eq
                    (length (listSyntax.mk_append (left, right)),
                     intSyntax.mk_plus (length left, length right))
                end
            else raise ERR "string" "expected an empty sequence argument"
        | (_, [target]) =>
            if Type.compare (Term.type_of target, Type.bool) = EQUAL then
              target
            else raise ERR "string"
              ("CPC string step " ^ name ^
               " omitted its conclusion; tracked replay obligation")
        | _ => raise ERR "string"
            ("CPC string step " ^ name ^
             " omitted its conclusion; tracked replay obligation")
      val target =
        let
          val _ =
            if name = "re_unfold_pos" andalso not (List.null args) then
              raise ERR "string"
                "re_unfold_pos expects no explicit arguments"
            else ()
        in
        inferred_target ()
        end
      (* Only this rung needs the assertion set, and it is reached only after
         the cheaper string rungs have failed, so the flattening stays behind
         a thunk.  ASM_SIMP_TAC turns every context assumption it uses into a
         hypothesis, so the premise conclusions are discharged again against
         the premises themselves; only the tracked assertion and scope
         hypotheses may survive into the replayed theorem. *)
      fun contextual_prove () =
        let
          val context =
            HOLset.listItems (#asserted_hyps state) @ scoped_hypotheses state @
            List.map Thm.concl prems
        in
          List.foldl (fn (premise, proved) => Drule.PROVE_HYP premise proved)
            (SmtStringProve.string_contextual_prove context target) prems
        end
      fun fail () =
        raise ERR "string"
          ("unsupported CPC string step: rule=" ^ name ^
           "; conclusion=" ^ Library.term_to_string target ^
           "; attempted rungs=[rewrite, theory, contextual]")
      fun concat_unify_prove rev =
        case prems of
          [concat_equality, length_equality] =>
            let
              fun stage label work = work ()
                handle Feedback.HOL_ERR holerr => raise ERR "string"
                  ("concat_unify " ^ label ^ ": " ^
                   Feedback.message_of holerr)
              val from_end =
                if Term.aconv rev boolSyntax.T then true
                else if Term.aconv rev boolSyntax.F then false
                else raise ERR "string"
                  "concat_unify direction argument is not Boolean"
              val (left_string, right_string) =
                boolSyntax.dest_eq (Thm.concl concat_equality)
              val (left_selected, right_selected) = boolSyntax.dest_eq target
              val string_carrier =
                is_smtstr_type (Term.type_of left_string) andalso
                is_smtstr_type (Term.type_of right_string)
              val sequence_carrier =
                Lib.can listSyntax.dest_list_type (Term.type_of left_string)
                andalso Type.compare
                  (Term.type_of left_string, Term.type_of right_string) = EQUAL
              val _ = string_carrier orelse sequence_carrier orelse
                raise ERR "string"
                  "concat_unify expects String or same-element Seq operands"
              val direct =
                if Term.aconv (Thm.concl concat_equality) target then
                  SOME concat_equality
                else if Term.aconv
                    (Thm.concl (Thm.SYM concat_equality)) target then
                  SOME (Thm.SYM concat_equality)
                else NONE
            in
              case direct of
                SOME theorem => theorem
              | NONE =>
                  let
                    val (operator, dest, mk, assoc, empty,
                         nil_left, nil_right) =
                      if string_carrier then
                        let
                          val operator = Term.prim_mk_const
                            {Thy = "smtstring", Name = "smtstr_concat"}
                          fun dest term =
                            case boolSyntax.strip_comb term of
                              (head, [left, right]) =>
                                if Term.aconv head operator then (left, right)
                                else raise ERR "string" "not a String concat"
                            | _ => raise ERR "string" "not a String concat"
                        in
                          (operator, dest,
                           fn (left, right) =>
                             Term.list_mk_comb (operator, [left, right]),
                           smtstringTheory.smtstr_concat_assoc,
                           empty_string (),
                           smtstringTheory.smtstr_concat_nil_left,
                           smtstringTheory.smtstr_concat_nil_right)
                        end
                      else
                        let
                          val element = listSyntax.dest_list_type
                            (Term.type_of left_string)
                          val empty = listSyntax.mk_nil element
                          val operator = Lib.fst (boolSyntax.strip_comb
                            (listSyntax.mk_append (empty, empty)))
                        in
                          (operator, listSyntax.dest_append,
                           listSyntax.mk_append,
                           Thm.SYM
                             (Drule.SPEC_ALL listTheory.APPEND_ASSOC),
                           empty,
                           Thm.CONJUNCT1 listTheory.APPEND,
                           listTheory.APPEND_NIL)
                        end
                    val left_decomposition = stage
                      "left outer-spine decomposition" (fn () =>
                        outer_edge_decomposition operator dest mk assoc
                          empty nil_left nil_right from_end left_string
                          left_selected)
                    val right_decomposition = stage
                      "right outer-spine decomposition" (fn () =>
                        outer_edge_decomposition operator dest mk assoc
                          empty nil_left nil_right from_end right_string
                          right_selected)
                    val canonical_equality = Thm.TRANS
                      (Thm.SYM (#theorem left_decomposition))
                      (Thm.TRANS concat_equality
                        (#theorem right_decomposition))
                    val represented_equality = stage
                      "representation lowering" (fn () =>
                        if string_carrier then
                          Conv.CONV_RULE
                            (Conv.BINOP_CONV (Conv.REWR_CONV
                              smtstringTheory.smtstr_rep_concat))
                            (Thm.AP_TERM
                              (Term.prim_mk_const
                                {Thy = "smtstring", Name = "smtstr_rep"})
                              canonical_equality)
                        else canonical_equality)
                    val represented_length = stage
                      "length normalization" (fn () => Rewrite.REWRITE_RULE
                        [smtstringTheory.smtstr_len_def,
                         integerTheory.INT_OF_NUM_EQ] length_equality)
                    val (left_append, right_append) =
                      boolSyntax.dest_eq (Thm.concl represented_equality)
                    val (left_prefix, left_suffix) = stage
                      "left concat decomposition" (fn () =>
                        listSyntax.dest_append left_append)
                    val (right_prefix, right_suffix) = stage
                      "right concat decomposition" (fn () =>
                        listSyntax.dest_append right_append)
                    val cancellation_schema =
                      if from_end then
                        Thm.CONJUNCT2 listTheory.APPEND_11_LENGTH
                      else Thm.CONJUNCT1 listTheory.APPEND_11_LENGTH
                    val cancellation = stage "cancellation specialization"
                      (fn () => Drule.ISPECL
                        [left_prefix, left_suffix,
                         right_prefix, right_suffix]
                        cancellation_schema)
                    val equivalence = stage "length discharge" (fn () =>
                      let
                        val expected = Lib.fst
                          (boolSyntax.dest_imp (Thm.concl cancellation))
                        val received = Thm.concl represented_length
                        val _ = Term.aconv expected received orelse
                          raise ERR "string"
                            ("expected " ^ Library.term_to_string expected ^
                             "; received " ^
                             Library.term_to_string received)
                      in
                        Thm.MP cancellation represented_length
                      end)
                    val components = stage "append cancellation" (fn () =>
                      Thm.EQ_MP equivalence represented_equality)
                    val represented_result =
                      if from_end then Thm.CONJUNCT2 components
                      else Thm.CONJUNCT1 components
                  in
                    if string_carrier then
                      let
                        val constructor = Term.mk_thy_const
                          {Thy = "smtstring", Name = "SmtStr",
                           Ty = Type.--> (Term.type_of left_prefix,
                             Term.type_of left_selected)}
                      in
                        stage "representation injectivity" (fn () =>
                          Conv.CONV_RULE
                            (Conv.BINOP_CONV (Conv.REWR_CONV
                              smtstringTheory.SmtStr_smtstr_rep))
                            (Thm.AP_TERM constructor represented_result))
                      end
                    else represented_result
                  end
            end
        | _ => raise ERR "string"
            "concat_unify expects equality and length premises"
      fun re_unfold_pos_prove () =
        case prems of
          [membership] =>
            let
              val (membership_head, membership_args) =
                boolSyntax.strip_comb (Thm.concl membership)
              val (string, regex) =
                case membership_args of
                  [string, regex] =>
                    if same_const "smtstring" "smt_in_re" membership_head
                    then (string, regex)
                    else raise ERR "string"
                      "re_unfold_pos premise is not membership"
                | _ => raise ERR "string"
                    "re_unfold_pos premise is not binary membership"
              fun adapt_decomposition source_theorem target =
                let
                  val source_atoms = Drule.CONJUNCTS source_theorem
                  fun literal_equality theorem =
                    let
                      val (head, operands) = boolSyntax.strip_comb
                        (Thm.concl theorem)
                      val regex =
                        case operands of
                          [_, regex] => regex
                        | _ => raise ERR "string"
                            "not a binary membership atom"
                      val to_re =
                        case boolSyntax.strip_comb regex of
                          (to_re, [_]) => to_re
                        | _ => raise ERR "string"
                            "not a literal membership atom"
                      val _ = same_const "smtstring" "smt_in_re" head
                        andalso same_const "smtstring" "reglan_to_re" to_re
                        orelse raise ERR "string"
                          "not a literal membership atom"
                    in
                      Thm.EQ_MP
                        (Conv.REWR_CONV smtstringTheory.smt_in_re_to_re
                          (Thm.concl theorem)) theorem
                    end
                  val literal_equalities = List.mapPartial
                    (Lib.total literal_equality) source_atoms
                  fun exact_literal_rewrite [] _ =
                        raise Conv.UNCHANGED
                    | exact_literal_rewrite (theorem :: rest) term =
                        let
                          val (left, _) = boolSyntax.dest_eq
                            (Thm.concl theorem)
                        in
                          if Term.aconv left term then theorem
                          else exact_literal_rewrite rest term
                        end
                  val rewrite_literals = Conv.DEPTH_CONV
                    (exact_literal_rewrite literal_equalities)
                  val candidates = List.map
                    (Conv.CONV_RULE rewrite_literals)
                    (source_atoms @ literal_equalities)
                  fun prove_atom atom =
                    case List.find
                        (fn theorem => Term.aconv
                          (Thm.concl theorem) atom) candidates of
                      SOME theorem => theorem
                    | NONE => raise ERR "string"
                        ("re_unfold_pos component did not match: " ^
                         Library.term_to_string atom ^ "; available: " ^
                         String.concatWith "; "
                           (List.map (Library.term_to_string o Thm.concl)
                             candidates))
                  val assembled = Drule.LIST_CONJ
                    (List.map prove_atom (boolSyntax.strip_conj target))
                  val reassociate = Drule.CONJUNCTS_AC
                    (Thm.concl assembled, target)
                in
                  Thm.EQ_MP reassociate assembled
                end
              fun expose_preferred theorem = Conv.BETA_RULE
                (Rewrite.PURE_REWRITE_RULE
                  [boolTheory.LET_THM,
                   smtstringTheory.cpc_re_unfold_pos_preferred_def,
                   smtstringTheory.cpc_re_unfold_pos_ordinary_def,
                   smtstringTheory.cpc_re_unfold_pos_endpoints_def]
                  theorem)
              fun normalize_preferred decomposition_regex theorem =
                let
                  val {witness = selector, ...} =
                    CPC_ProofParser.cpc_re_unfold_pos_decomposition
                      string decomposition_regex
                  val selectors = HolKernel.find_terms
                    boolSyntax.is_select (Thm.concl theorem)
                  val _ = List.exists (Term.aconv selector) selectors
                    orelse raise ERR "string"
                      ("re_unfold_pos authoritative selector is absent; " ^
                       "expected " ^ Library.term_to_string selector ^
                       "; found " ^ String.concatWith "; "
                         (List.map Library.term_to_string selectors))
                  val frozen = Term.variant
                    (Term.free_vars (Thm.concl theorem))
                    (Term.mk_var
                      ("re_unfold_pos_frozen_pieces",
                       Term.type_of selector))
                  val protected_string = Term.variant
                    (frozen :: Term.free_vars (Thm.concl theorem))
                    (Term.mk_var
                      ("re_unfold_pos_input", Term.type_of string))
                  val frozen_conclusion = Term.subst
                    [{redex = selector, residue = frozen},
                     {redex = string, residue = protected_string}]
                    (Thm.concl theorem)
                  val string_list_rewrites = Drule.CONJUNCTS
                    smtstringTheory.smtstr_concat_list_def
                  val normalized_frozen = Conv.BETA_RULE
                    (simpLib.SIMP_CONV
                      (simpLib.++
                        (simpLib.++ (boolSimps.bool_ss,
                           numSimps.REDUCE_ss),
                         listSimps.LIST_ss))
                      ([boolTheory.LET_THM,
                        listTheory.GENLIST_NUMERALS,
                        listTheory.GENLIST_AUX,
                        listTheory.LIST_REL_def] @
                       string_list_rewrites)
                      frozen_conclusion)
                  (* LIST simplification exposes the head of a nonempty
                     GENLIST as HD.  CPC's component dictionary names that
                     same projection uniformly as EL 0; restore precisely
                     that surface form while the authoritative SELECT is
                     still protected by [frozen]. *)
                  val hd_to_el0 = Thm.SYM
                    (Drule.SPEC_ALL
                      (Thm.CONJUNCT1 listTheory.EL))
                  val normalized_frozen =
                    Rewrite.PURE_REWRITE_RULE [hd_to_el0]
                      normalized_frozen
                  val normalized = observed_inst
                    [{redex = frozen, residue = selector},
                     {redex = protected_string, residue = string}]
                    normalized_frozen
                in
                  Thm.EQ_MP normalized theorem
                end
            in
              case boolSyntax.strip_comb regex of
                (star, [body]) =>
                  if same_const "smtstring" "reglan_star" star then
                    let
                      val expanded = concat_regexps [body, regex, body]
                      val expansion = normalize_preferred expanded
                        (expose_preferred (Drule.MATCH_MP
                          smtstringTheory.smt_in_re_star_cpc_preferred
                          membership))
                    in
                      if Term.aconv (Thm.concl expansion) target then expansion
                      else
                        let
                          val normalized_expansion =
                            Rewrite.REWRITE_RULE
                              [smtstringTheory.smtstr_concat_assoc]
                              expansion
                          val (source_empty, source_rest) =
                            boolSyntax.dest_disj
                              (Thm.concl normalized_expansion)
                          val (source_single, source_decomposition) =
                            boolSyntax.dest_disj source_rest
                          val (target_empty, target_rest) =
                            boolSyntax.dest_disj target
                          val (target_single, target_decomposition) =
                            boolSyntax.dest_disj target_rest
                          val _ = Term.aconv source_empty target_empty orelse
                            raise ERR "string"
                              "re_unfold_pos empty arm mismatch"
                          val _ = Term.aconv source_single target_single orelse
                            raise ERR "string"
                              "re_unfold_pos single-match arm mismatch"
                          val decomposition = adapt_decomposition
                            (Thm.ASSUME source_decomposition)
                            target_decomposition
                          val empty_case = Thm.DISJ1
                            (Thm.ASSUME source_empty) target_rest
                          val single_case = Thm.DISJ2 target_empty
                            (Thm.DISJ1 (Thm.ASSUME source_single)
                              target_decomposition)
                          val decomposition_case = Thm.DISJ2 target_empty
                            (Thm.DISJ2 target_single decomposition)
                          val rest_case = Thm.DISJ_CASES
                            (Thm.ASSUME source_rest) single_case
                            decomposition_case
                        in
                          Thm.DISJ_CASES normalized_expansion empty_case
                            rest_case
                        end
                    end
                  else raise ERR "string"
                    "re_unfold_pos expects star or concatenation membership"
              | (concat, [_, _]) =>
                  if same_const "smtstring" "reglan_concat" concat then
                    let
                      val regex_operator = Term.prim_mk_const
                        {Thy = "smtstring", Name = "reglan_concat"}
                      fun dest_regex term =
                        case boolSyntax.strip_comb term of
                          (head, [left, right]) =>
                            if Term.aconv head regex_operator then
                              (left, right)
                            else raise ERR "string" "not a regex concat"
                        | _ => raise ERR "string" "not a regex concat"
                      val regexps =
                        CPC_ProofParser.cpc_re_unfold_pos_regexps regex
                      fun mk_regex (left, right) = Term.list_mk_comb
                        (regex_operator, [left, right])
                      val regex_canonical =
                        regex_components_right_canonical dest_regex
                          mk_regex regex regexps
                      val regex_list = listSyntax.mk_list
                        (regexps, Term.type_of (List.hd regexps))
                      val nonempty = boolSyntax.mk_neg
                        (boolSyntax.mk_eq (regex_list,
                          listSyntax.mk_nil (Term.type_of
                            (List.hd regexps))))
                      val nonempty = Drule.EQT_ELIM
                        (computeLib.EVAL_CONV nonempty)
                      val normalized_membership = Thm.EQ_MP
                        (Thm.SPEC string regex_canonical) membership
                      val choice_theorem =
                        smtstringTheory.smt_in_re_concat_list_cpc_preferred
                      val free_variables =
                        Term.free_vars (Thm.concl choice_theorem)
                      val regex_list_variable = valOf (List.find
                        (fn variable => Type.compare
                          (Term.type_of variable,
                           Term.type_of regex_list) = EQUAL)
                        free_variables)
                      val string_variable = valOf (List.find
                        (fn variable => Type.compare
                          (Term.type_of variable,
                           Term.type_of string) = EQUAL)
                        free_variables)
                      (* [string] may itself contain an unrelated component
                         selector.  Protect it before simplifying the outer
                         regex-list premise, so the inner selector remains
                         byte-for-byte unchanged. *)
                      val protected_string = Term.variant
                        (Term.free_vars string @ free_variables)
                        (Term.mk_var
                          ("re_unfold_pos_input", Term.type_of string))
                      val choice_theorem = observed_inst
                        [{redex = regex_list_variable,
                          residue = regex_list},
                         {redex = string_variable,
                          residue = protected_string}]
                        choice_theorem
                      val reglan_list_rewrites = Drule.CONJUNCTS
                        smtstringTheory.reglan_concat_list_def
                      val choice_theorem = Conv.BETA_RULE
                        (Rewrite.PURE_REWRITE_RULE
                          (reglan_list_rewrites @
                           [listTheory.list_case_def,
                            listTheory.LENGTH]) choice_theorem)
                      val choice_theorem = simpLib.SIMP_RULE
                        (simpLib.++
                          (boolSimps.bool_ss, numSimps.REDUCE_ss))
                        [] choice_theorem
                      val choice_theorem = observed_inst
                        [{redex = protected_string, residue = string}]
                        choice_theorem
                      val expected_premise = Lib.fst
                        (boolSyntax.dest_imp (Thm.concl choice_theorem))
                      val choice_premise =
                        if Term.aconv expected_premise
                            (Thm.concl normalized_membership) then
                          normalized_membership
                        else Thm.CONJ nonempty normalized_membership
                      val _ = Term.aconv expected_premise
                        (Thm.concl choice_premise) orelse
                        raise ERR "string"
                          ("re_unfold_pos n-ary premise mismatch: expected " ^
                           Library.term_to_string expected_premise ^
                           "; received " ^ Library.term_to_string
                             (Thm.concl choice_premise))
                      val raw_expansion = Drule.MATCH_MP
                        choice_theorem choice_premise
                      (* Expose the one preferred selector, then freeze it
                         while normalizing only the decomposition it carries. *)
                      val expansion = normalize_preferred regex
                        (expose_preferred raw_expansion)
                    in
                      if Term.aconv (Thm.concl expansion) target then expansion
                      else adapt_decomposition expansion target
                    end
                  else raise ERR "string"
                    "re_unfold_pos expects star or concatenation membership"
              | _ => raise ERR "string"
                  "re_unfold_pos expects star or concatenation membership"
            end
        | _ => raise ERR "string" "re_unfold_pos expects one premise"
      fun string_reduction_prove () =
        case args of
          [substring] =>
            let
              val theorem = substring_reduction_theorem substring
              val normalized_theorem = Rewrite.PURE_REWRITE_RULE
                [integerTheory.int_ge, integerTheory.int_gt] theorem
              val normalization = Rewrite.PURE_REWRITE_CONV
                [integerTheory.int_ge, integerTheory.int_gt] target
              val normalized = boolSyntax.rhs (Thm.concl normalization)
            in
              if Term.aconv (Thm.concl normalized_theorem) normalized then
                Thm.EQ_MP (Thm.SYM normalization) normalized_theorem
              else raise ERR "string_reduction"
                ("certificate conclusion differs from the checked schema: " ^
                 Library.term_to_string target ^ "; normalized to: " ^
                 Library.term_to_string normalized ^ "; expected: " ^
                 Library.term_to_string (Thm.concl normalized_theorem))
            end
        | _ => raise ERR "string_reduction"
            "expected exactly one substring argument"
      fun re_loop_elim_prove () =
        let
          val _ = List.null prems orelse raise ERR "re-loop-elim"
            "expected no premises"
          val (source, destination) = dest_reglan_equiv target
          val (loop_head, loop_args) = boolSyntax.strip_comb source
          val (regex, lower, upper) =
            if same_const "smtstring" "reglan_loop" loop_head then
              case loop_args of
                [regex, lower, upper] => (regex, lower, upper)
              | _ => raise ERR "re-loop-elim" "re.loop has wrong arity"
            else raise ERR "re-loop-elim"
              "source is not a regular-expression loop"
          val _ = Term.aconv lower upper orelse raise ERR "re-loop-elim"
            "only exact finite loops have a concatenation expansion"
          val count = numSyntax.dest_numeral upper
            handle Feedback.HOL_ERR _ => raise ERR "re-loop-elim"
              "loop bound is not a numeral"
          val count_int = Arbnum.toInt count
            handle Overflow => raise ERR "re-loop-elim"
              "loop bound is too large to replay"
          fun exact theorem expected =
            if Term.aconv (Thm.concl theorem) expected then theorem
            else raise ERR "re-loop-elim"
              ("derived theorem does not match the certificate target: " ^
               Library.term_to_string (Thm.concl theorem) ^ "; expected " ^
               Library.term_to_string expected)
          fun instantiate theorem expected =
            let
              val generic = Drule.SPEC_ALL theorem
            in
              Drule.INST_TY_TERM
                (Term.match_term (Thm.concl generic) expected) generic
            end
          fun equivalent left right =
            Term.list_mk_comb (reglan_equiv_tm, [left, right])
          fun power n = Term.list_mk_comb
            (``reglan_power``, [regex, numSyntax.mk_numeral
              (Arbnum.fromInt n)])
          fun concat left right =
            binary_app "smtstring" "reglan_concat" left right
          fun power_expansion 0 result =
                let
                  val theorem = instantiate
                    smtstringTheory.reglan_equiv_power_zero
                    (equivalent (power 0) result)
                in exact theorem (equivalent (power 0) result) end
            | power_expansion 1 result =
                let
                  val theorem = instantiate
                    smtstringTheory.reglan_equiv_power_one
                    (equivalent (power 1) result)
                in exact theorem (equivalent (power 1) result) end
            | power_expansion n result =
                let
                  val (head, operands) = boolSyntax.strip_comb result
                  val (first, rest) =
                    if same_const "smtstring" "reglan_concat" head then
                      case operands of
                        [first, rest] => (first, rest)
                      | _ => raise ERR "re-loop-elim"
                          "expanded concatenation has wrong arity"
                    else raise ERR "re-loop-elim"
                      "expanded loop is not a concatenation"
                  val _ = Term.aconv first regex orelse
                    raise ERR "re-loop-elim"
                      "expanded loop changes its repeated expression"
                  val tail = power_expansion (n - 1) rest
                  val lifted = Drule.MATCH_MP
                    smtstringTheory.reglan_concat_equiv
                    (Thm.CONJ (replay_reglan_refl regex) tail)
                  val predecessor = numSyntax.mk_numeral
                    (Arbnum.fromInt (n - 1))
                  val raw_step_target = equivalent
                    (Term.list_mk_comb
                      (``reglan_power``,
                       [regex, numSyntax.mk_suc predecessor]))
                    (concat regex (power (n - 1)))
                  val step = reduceLib.REDUCE_RULE (instantiate
                    smtstringTheory.reglan_equiv_power_suc raw_step_target)
                  val theorem = replay_reglan_trans step lifted
                in exact theorem (equivalent (power n) result) end
          val loop_to_power = replay_reglan_sym (instantiate
            smtstringTheory.reglan_equiv_power_loop
            (equivalent (power count_int) source))
          val theorem = replay_reglan_trans loop_to_power
            (power_expansion count_int destination)
        in exact theorem target end
      val is_substring_reduction =
        name = "string_reduction" andalso
        (case args of
           [substring] => Lib.can substring_reduction_theorem substring
         | _ => false)
      val is_string_eager_reduction =
        name = "string_eager_reduction" andalso
        (case args of
           [argument] => Lib.can string_eager_reduction_theorem argument
         | _ => false)
    in
      (* `str` is cvc5's macro name for both String and Seq theory steps.
         Dispatch on HOL's carrier, rather than the macro spelling, so the
         Phase-4 String route remains unchanged. *)
      if name = "concat_unify" then
        profile "CPC(rung:string/concat_unify)" concat_unify_prove
          (Lib.singleton_of_list args handle Feedback.HOL_ERR _ =>
            raise ERR "string"
              "concat_unify expects one direction argument")
      else if name = "re_unfold_pos" then
        profile "CPC(rung:string/re_unfold_pos)"
          re_unfold_pos_prove ()
      else if is_substring_reduction then
        profile "CPC(rung:string/string_reduction)"
          string_reduction_prove ()
      else if is_string_eager_reduction then
        profile "CPC(rung:string/string_eager_reduction)"
          string_eager_reduction_theorem (List.hd args)
      else if name = "string_length_pos" then
        profile "CPC(rung:string/string_length_pos)"
          (fn string => string_length_pos_theorem string)
          (expect_one_arg "string_length_pos" args)
      else if name = "re-loop-elim" then
        profile "CPC(rung:string/re-loop-elim)"
          re_loop_elim_prove ()
      else if SmtSeqProve.has_seq_type target then
        let
          val context =
            HOLset.listItems (#asserted_hyps state) @ scoped_hypotheses state @
            List.map Thm.concl prems
          val thm = profile "CPC(rung:string/seq_contextual)"
            (fn target =>
              SmtResource.or_else
                (fn () => SmtSeqProve.seq_prove_with_admission admit target)
                (fn () =>
                  SmtSeqProve.seq_contextual_prove_with_admission
                    admit context target)) target
        in
          List.foldl (fn (premise, proved) => Drule.PROVE_HYP premise proved)
            thm prems
        end
      else
        profile "CPC(rung:string/rewrite)"
          SmtStringProve.string_rewrite_prove target
        handle Feedback.HOL_ERR _ =>
        profile "CPC(rung:string/theory)"
          (SmtStringProve.string_prove arith_prove) target
        handle Feedback.HOL_ERR _ =>
        profile "CPC(rung:string/contextual)" contextual_prove ()
        handle Feedback.HOL_ERR _ =>
        profile "CPC(rung:string/unsupported)" fail ()
    end

  fun rare_string_app thy constant arguments =
    SmtLib_Theories.apply_native_const
      (Term.prim_mk_const {Thy = thy, Name = constant}) arguments

  fun rare_string_expected_target name args =
    let
      val app = rare_string_app
      fun is_empty_string tm =
        case boolSyntax.strip_comb tm of
          (head, [chars]) =>
            (case Lib.total Term.dest_thy_const head of
               SOME {Thy = "smtstring", Name = "SmtStr", ...} =>
                 listSyntax.is_nil chars
             | _ => false)
        | _ => false
      fun is_string tm = is_smtstr_type (Term.type_of tm)
      fun concat_two (left, right) =
        if is_string left then app "smtstring" "smtstr_concat" [left, right]
        else listSyntax.mk_append (left, right)
      fun concat [] = raise ERR name "expected a nonempty concat operand list"
        | concat (first :: rest) = List.foldl
            (fn (right, left) => concat_two (left, right)) first rest
      fun list_arg tm =
        case Lib.total listSyntax.dest_list tm of
          SOME (terms, _) => terms
        | NONE => if is_empty_string tm then [] else [tm]
      fun length sequence =
        if is_string sequence then app "smtstring" "smtstr_len" [sequence]
        else Term.mk_comb
          (intSyntax.int_injection, listSyntax.mk_length sequence)
      fun contains (sequence, sub) =
        if is_string sequence then
          app "smtstring" "smtstr_contains" [sequence, sub]
        else app "rich_list" "IS_SUBLIST" [sequence, sub]
      fun prefixof (prefix, sequence) =
        if is_string prefix then
          app "smtstring" "smtstr_prefixof" [prefix, sequence]
        else listSyntax.mk_isprefix (prefix, sequence)
      fun substr (sequence, start, count) =
        if is_string sequence then
          app "smtstring" "smtstr_substr" [sequence, start, count]
        else app "HolSmt" "smt_seq_extract" [sequence, start, count]
      fun replace (sequence, pattern, replacement) =
        if is_string sequence then app "smtstring" "smtstr_replace"
          [sequence, pattern, replacement]
        else app "HolSmt" "smt_seq_replace"
          [sequence, pattern, replacement]
      fun replace_all (sequence, pattern, replacement) =
        if is_string sequence then app "smtstring" "smtstr_replace_all"
          [sequence, pattern, replacement]
        else app "HolSmt" "smt_seq_replace_all"
          [sequence, pattern, replacement]
      fun update (sequence, index, replacement) =
        if is_string sequence then app "smtstring" "smtstr_update"
          [sequence, index, replacement]
        else app "HolSmt" "smt_seq_update" [sequence, index, replacement]
      fun empty sequence =
        if is_string sequence then app "smtstring" "SmtStr"
          [listSyntax.mk_nil numSyntax.num]
        else listSyntax.mk_nil (listSyntax.eltype sequence)
      fun eq (left, right) = boolSyntax.mk_eq (left, right)
      fun checked label action = action ()
        handle Feedback.HOL_ERR holerr =>
          raise ERR name (label ^ ": " ^ Feedback.message_of holerr)
      fun concat_context xs z zs = concat (list_arg xs @ z :: list_arg zs)
      fun bad_shape () = raise ERR name
        ("cvc5-1.3.4 RARE rule " ^ name ^
         " received the wrong argument shape")
    in
      case (name, args) of
        ("str-contains-split-char", [x, y, zs, w]) =>
          let
            val tail = y :: list_arg zs
            val suffix = checked "split suffix" (fn () => concat tail)
            val whole = checked "split whole" (fn () => concat (x :: tail))
            val whole_contains = checked "split whole contains"
              (fn () => contains (whole, w))
            val left_contains = checked "split left contains"
              (fn () => contains (x, w))
            val right_contains = checked "split right contains"
              (fn () => contains (suffix, w))
          in
            checked "split equality" (fn () => eq (whole_contains,
              boolSyntax.mk_disj (left_contains, right_contains)))
          end
      | ("str-contains-concat-find", [xs, z, y, zs]) =>
          eq (contains (concat_context xs z zs, y), boolSyntax.T)
      | ("str-contains-concat-find-contra", [xs, z, y, zs]) =>
          eq (contains (y, concat_context xs z zs), boolSyntax.F)
      | ("str-contains-leq-len-eq", [x, y]) =>
          eq (contains (x, y), eq (x, y))
      | ("str-contains-emp", [x, y]) =>
          eq (contains (x, y), boolSyntax.T)
      | ("str-contains-char", [x, y]) =>
          eq (contains (x, y),
            boolSyntax.mk_disj (eq (empty x, y), eq (x, y)))
      | ("str-contains-char", [x, y, _]) =>
          rare_string_expected_target name [x, y]
      | ("str-len-replace-inv", [t, s, r]) =>
          eq (length (replace (t, s, r)), length t)
      | ("str-len-replace-all-inv", [t, s, r]) =>
          eq (length (replace_all (t, s, r)), length t)
      | ("str-len-update-inv", [t, n, r]) =>
          eq (length (update (t, n, r)), length t)
      | ("str-len-substr-in-range", [s, n, m]) =>
          eq (length (substr (s, n, m)), m)
      | ("str-len-concat-rec", [s1, s2, s3]) =>
          let val tail = s2 :: list_arg s3 in
            eq (length (concat (s1 :: tail)),
              intSyntax.mk_plus (length s1, length (concat tail)))
          end
      | ("str-len-eq-zero-concat-rec", [s1, s2, s3]) =>
          let val tail = s2 :: list_arg s3 in
            eq (eq (length (concat (s1 :: tail)), intSyntax.zero_tm),
              boolSyntax.mk_conj (eq (s1, empty s1),
                eq (length (concat tail), intSyntax.zero_tm)))
          end
      | ("str-len-eq-zero-concat-rec", [s1, s2, s3, _]) =>
          rare_string_expected_target name [s1, s2, s3]
      | ("str-len-eq-zero-base", [s]) =>
          eq (eq (length s, intSyntax.zero_tm), eq (s, empty s))
      | ("str-len-eq-zero-base", [s, _]) =>
          rare_string_expected_target name [s]
      | ("str-prefixof-elim", [s, t]) =>
          eq (prefixof (s, t),
            eq (s, substr (t, intSyntax.zero_tm, length s)))
      | ("str-prefixof-eq", [s, t]) =>
          eq (prefixof (s, t), eq (s, t))
      | ("str-prefixof-one", [s, t]) =>
          eq (prefixof (s, t), contains (t, s))
      | _ => bad_shape ()
    end

  fun replay_contains_split_char prems args =
    case prems of
      [length_one] =>
        let
          fun phase label action = action ()
            handle Feedback.HOL_ERR holerr =>
              raise ERR "str-contains-split-char"
                (label ^ ": " ^ Feedback.message_of holerr)
          fun typed tm = Library.term_to_string tm ^ " : " ^
            Parse.type_to_string (Term.type_of tm)
          val expected = phase "could not derive the exact conclusion"
            (fn () => rare_string_expected_target
              "str-contains-split-char" args)
            handle Feedback.HOL_ERR holerr =>
              raise ERR "str-contains-split-char"
                (Feedback.message_of holerr ^ "; args=[" ^
                 String.concatWith ", " (List.map typed args) ^ "]")
          fun length sequence =
            if is_smtstr_type (Term.type_of sequence) then
              Term.mk_comb
                (Term.prim_mk_const
                  {Thy = "smtstring", Name = "smtstr_len"}, sequence)
            else Term.mk_comb
              (intSyntax.int_injection, listSyntax.mk_length sequence)
          val expected_premise = phase "could not derive the length premise"
            (fn () =>
            case args of
              [_, _, _, needle] => boolSyntax.mk_eq
                (length needle, intSyntax.one_tm)
            | _ => raise ERR "str-contains-split-char"
                "received the wrong argument shape")
          val _ = Term.aconv (Thm.concl length_one) expected_premise orelse
            raise ERR "str-contains-split-char"
              "length premise does not match the needle argument"
          val target = expected
          val theorem = phase "could not prove the exact conclusion" (fn () =>
            if SmtSeqProve.has_seq_type target then
              Tactical.TAC_PROOF
                (([Thm.concl length_one], target),
                 bossLib.ASM_SIMP_TAC (bossLib.srw_ss ())
                   [smtstringTheory.IS_SUBLIST_APPEND_len_one,
                    listTheory.APPEND_ASSOC])
            else Tactical.TAC_PROOF
              (([Thm.concl length_one], target),
               bossLib.ASM_SIMP_TAC (bossLib.srw_ss ())
                 [smtstringTheory.smtstr_contains_concat_len_one,
                  smtstringTheory.smtstr_concat_assoc]))
        in
          Drule.PROVE_HYP length_one theorem
        end
    | _ => raise ERR "str-contains-split-char"
        "expected exactly one length-one premise"

  fun rare_string_expected_premises name args =
    let
      val app = rare_string_app
      fun is_string tm = is_smtstr_type (Term.type_of tm)
      fun length sequence =
        if is_string sequence then app "smtstring" "smtstr_len" [sequence]
        else Term.mk_comb
          (intSyntax.int_injection, listSyntax.mk_length sequence)
      fun contains (sequence, sub) =
        if is_string sequence then
          app "smtstring" "smtstr_contains" [sequence, sub]
        else app "rich_list" "IS_SUBLIST" [sequence, sub]
      fun eq (left, right) = boolSyntax.mk_eq (left, right)
      fun true_eq proposition = eq (proposition, boolSyntax.T)
      fun geq (left, right) = intSyntax.mk_geq (left, right)
      fun bad_shape () = raise ERR name
        ("cvc5-1.3.4 RARE rule " ^ name ^
         " received the wrong argument shape")
    in
      case (name, args) of
        ("str-contains-concat-find", [_, z, y, _]) =>
          [true_eq (contains (z, y))]
      | ("str-contains-concat-find-contra", [_, z, y, _]) =>
          [eq (contains (y, z), boolSyntax.F)]
      | ("str-contains-leq-len-eq", [x, y]) =>
          [true_eq (geq (length y, length x))]
      | ("str-contains-emp", [_, y]) =>
          [eq (length y, intSyntax.zero_tm)]
      | ("str-contains-char", [x, _]) =>
          [eq (length x, intSyntax.one_tm)]
      | ("str-contains-char", [x, y, _]) =>
          rare_string_expected_premises name [x, y]
      | ("str-len-replace-inv", [_, s, r]) =>
          [eq (length s, length r)]
      | ("str-len-replace-all-inv", [_, s, r]) =>
          [eq (length s, length r)]
      | ("str-len-substr-in-range", [s, n, m]) =>
          [true_eq (geq (n, intSyntax.zero_tm)),
           true_eq (geq (m, intSyntax.zero_tm)),
           true_eq (geq (length s, intSyntax.mk_plus (n, m)))]
      | ("str-prefixof-eq", [s, t]) =>
          [true_eq (geq (length s, length t))]
      | ("str-prefixof-one", [_, t]) =>
          [eq (length t, intSyntax.one_tm)]
      | ("str-len-update-inv", [_, _, _]) => []
      | ("str-len-concat-rec", [_, _, _]) => []
      | ("str-len-eq-zero-concat-rec", [_, _, _]) => []
      | ("str-len-eq-zero-concat-rec", [_, _, _, _]) => []
      | ("str-len-eq-zero-base", [_]) => []
      | ("str-len-eq-zero-base", [_, _]) => []
      | ("str-prefixof-elim", [_, _]) => []
      | _ => bad_shape ()
    end

  fun replay_inventory_string_rule admit name prems args =
    let
      val expected = rare_string_expected_target name args
        handle Feedback.HOL_ERR holerr =>
          let val message = Feedback.message_of holerr in
            if String.isSubstring "received the wrong argument shape" message
            then raise Feedback.HOL_ERR holerr
            else raise ERR name
              ("cvc5-1.3.4 RARE rule " ^ name ^
               " received type-incompatible arguments")
          end
      val target = expected
      val expected_premises = rare_string_expected_premises name args
      val actual_premises = List.map Thm.concl prems
      val _ = ListPair.allEq (fn (actual, expected) =>
          Term.aconv actual expected)
        (actual_premises, expected_premises) orelse raise ERR name
          ("cvc5-1.3.4 RARE rule " ^ name ^
           " premises do not match its exact argument recipe")
      val context = List.map Thm.concl prems
      val theorem =
        if name = "str-prefixof-elim" then
          Drule.PART_MATCH Lib.I
            (if SmtSeqProve.has_seq_type target
             then HolSmtTheory.smt_seq_prefix_extract
             else smtstringTheory.smtstr_prefixof_substr) target
        else if SmtSeqProve.has_seq_type target then
          (SmtResource.or_else
             (fn () => SmtSeqProve.seq_prove_with_admission admit target)
             (fn () =>
               SmtSeqProve.seq_contextual_prove_with_admission
                 admit context target))
        else
          SmtResource.budget_ladder
            (SmtStringProve.string_rewrite_rung target)
            [SmtStringProve.string_contextual_rung context target]
    in
      List.foldl
        (fn (premise, proved) => Drule.PROVE_HYP premise proved)
        theorem prems
    end

  (* A theorem's hypotheses are a set, so HOL does not retain their source
     order.  Compare them as an exact alpha-equivalence multiset: counts are
     preserved, and removal follows HOL's deterministic hypothesis order. *)
  fun same_alpha_hypotheses expected actual =
    let
      fun remove _ [] = NONE
        | remove target (candidate :: rest) =
            if Term.aconv target candidate then SOME rest
            else Option.map (fn remaining => candidate :: remaining)
              (remove target rest)
      fun consume [] remaining = List.null remaining
        | consume (target :: rest) remaining =
            (case remove target remaining of
               SOME remaining => consume rest remaining
             | NONE => false)
    in
      List.length expected = List.length actual andalso
      consume expected actual
    end

  fun alpha_union terms =
    List.foldl (fn (term, accumulated) =>
      if List.exists (Term.aconv term) accumulated then accumulated
      else term :: accumulated) [] terms

  fun discharge_rare_inventory_contract name prems synthesized =
    let
      val expected_premises = Thm.hyp synthesized
      val supplied_premises = List.map Thm.concl prems
      val _ = same_alpha_hypotheses expected_premises supplied_premises
        orelse raise ERR name
          ("cvc5-1.3.4 RARE rule " ^ name ^
           " premises do not match its synthesized theorem hypotheses")
      val discharged = List.foldl
        (fn (premise, theorem) => Drule.PROVE_HYP premise theorem)
        synthesized prems
      val expected_final_hypotheses = alpha_union
        (List.concat (List.map Thm.hyp prems))
      val _ = same_alpha_hypotheses expected_final_hypotheses
          (Thm.hyp discharged) orelse
        raise ERR name
          ("cvc5-1.3.4 RARE rule " ^ name ^
           " violated its final hypothesis contract")
    in
      discharged
    end

  datatype rare_source_sexp =
      RareAtom of string
    | RareList of rare_source_sexp list

  fun parse_rare_source_sexp source =
    let
      fun space #"(" = " ( "
        | space #")" = " ) "
        | space character = String.str character
      val tokens = String.tokens Char.isSpace (String.translate space source)
      fun parse ("(" :: rest) =
            let
              fun items accumulated (")" :: rest) =
                    (RareList (List.rev accumulated), rest)
                | items _ [] = raise ERR "parse_rare_source_sexp"
                    "unterminated declarative RARE expression"
                | items accumulated tokens =
                    let val (item, rest) = parse tokens in
                      items (item :: accumulated) rest
                    end
              val (items, rest) = items [] rest
            in
              (items, rest)
            end
        | parse (")" :: _) = raise ERR "parse_rare_source_sexp"
            "unexpected ')' in declarative RARE expression"
        | parse (token :: rest) = (RareAtom token, rest)
        | parse [] = raise ERR "parse_rare_source_sexp"
            "empty declarative RARE expression"
      val (result, rest) = parse tokens
    in
      if List.null rest then result
      else raise ERR "parse_rare_source_sexp"
        "trailing tokens in declarative RARE expression"
    end

  fun rare_source_empty carrier =
    if is_smtstr_type (Term.type_of carrier) then
      Term.mk_comb
        (Term.prim_mk_const {Thy = "smtstring", Name = "SmtStr"},
         listSyntax.mk_nil numSyntax.num)
    else if listSyntax.is_list_type (Term.type_of carrier) then
      listSyntax.mk_nil (listSyntax.eltype carrier)
    else raise ERR "rare_source_empty"
      "expected a String or Seq carrier"

  fun rare_source_is_empty carrier =
    if is_smtstr_type (Term.type_of carrier) then
      (case boolSyntax.strip_comb carrier of
         (head, [characters]) =>
           (case Lib.total Term.dest_thy_const head of
              SOME {Thy = "smtstring", Name = "SmtStr", ...} =>
                listSyntax.is_nil characters
            | _ => false)
       | _ => false)
    else listSyntax.is_list_type (Term.type_of carrier) andalso
      listSyntax.is_nil carrier

  fun rare_source_structured_wrapper
      ({provenance, ...} : located_term) =
    case provenance of
      UnavailableProvenance "CPC structured-list metadata" => true
    | UnavailableProvenance "CPC structured-list alias" => true
    | _ => false

  fun rare_source_fixed_type source =
    case source of
      RareSourceString => SOME (Term.type_of ``SmtStr []``)
    | RareSourceRegex => SOME (reglan_ty)
    | RareSourceInt => SOME intSyntax.int_ty
    | RareSourceSeq => NONE
    | RareSourceElement => NONE

  fun rare_source_aggregate_name aggregate carrier_ty =
    case aggregate of
      RareSourceSeqConcat =>
        if is_smtstr_type carrier_ty then "str.++"
        else if listSyntax.is_list_type carrier_ty then "seq.++"
        else raise ERR "rare_source_aggregate_name"
          "sequence concatenation has a non-String/non-Seq carrier"
    | RareSourceRegexConcat => "re.++"
    | RareSourceRegexUnion => "re.union"
    | RareSourceRegexInter => "re.inter"

  fun rare_source_aggregate_head provenance =
    case provenance of
      ApplicationProvenance (head, operands) =>
        if List.exists (Lib.equal head)
             ["str.++", "seq.++", "re.++", "re.union", "re.inter"]
        then SOME (head, List.length operands)
        else NONE
    | _ => NONE

  fun rare_source_identity aggregate carrier =
    let
      fun constant symbol =
        SmtLib_Parser.apply_term theory_tmdict symbol [] []
      fun empty_string () =
        Term.mk_comb
          (Term.prim_mk_const {Thy = "smtstring", Name = "SmtStr"},
           listSyntax.mk_nil numSyntax.num)
    in
      case aggregate of
        RareSourceSeqConcat => rare_source_is_empty carrier
      | RareSourceRegexConcat => Term.aconv carrier
          (SmtLib_Parser.apply_term theory_tmdict "str.to_re" []
            [empty_string ()])
      | RareSourceRegexUnion => Term.aconv carrier (constant "re.none")
      | RareSourceRegexInter => Term.aconv carrier (constant "re.all")
    end

  fun rare_source_binary_head aggregate carrier_ty term =
    let
      val (head, operands) = boolSyntax.strip_comb term
      val expected =
        case aggregate of
          RareSourceSeqConcat =>
            if is_smtstr_type carrier_ty then
              {Thy = "smtstring", Name = "smtstr_concat"}
            else {Thy = "list", Name = "APPEND"}
        | RareSourceRegexConcat =>
            {Thy = "smtstring", Name = "reglan_concat"}
        | RareSourceRegexUnion =>
            {Thy = "smtstring", Name = "reglan_union"}
        | RareSourceRegexInter =>
            {Thy = "smtstring", Name = "reglan_inter"}
    in
      case (Lib.total Term.dest_thy_const head, operands) of
        (SOME {Thy, Name, ...}, [left, right]) =>
          if Thy = #Thy expected andalso Name = #Name expected
          then SOME (left, right)
          else NONE
      | _ => NONE
    end

  (* cvc5 serializes a :list substitution as its aggregate term, not as a
     synthetic @list.  The source metadata names that aggregate explicitly.
     Its outer variadic application denotes the exact lexical operands, a
     bare identity denotes [], and every other carrier term is a singleton.
     Application provenance is authoritative for the outer boundary because
     HOL elaboration left-folds variadic operators and erases unary
     wrappers. *)
  fun rare_source_native_list name formal aggregate
      ({term, provenance} : located_term) =
    let
      val carrier_ty = Term.type_of term
      val expected_head = rare_source_aggregate_name aggregate carrier_ty
      fun wrong message = raise ERR name
        ("cvc5-1.3.4 RARE rule " ^ name ^ " formal " ^ formal ^ " " ^
         message)
      fun split width aggregate_term tail =
        if width = 1 then aggregate_term :: tail
        else if width > 1 then
          (case rare_source_binary_head aggregate carrier_ty aggregate_term of
             SOME (left, right) => split (width - 1) left (right :: tail)
           | NONE => wrong
               "has aggregate syntax inconsistent with its operands")
        else wrong "has an empty aggregate application"
    in
      case rare_source_aggregate_head provenance of
        SOME (actual_head, width) =>
          if actual_head <> expected_head then
            wrong ("uses mismatched aggregate " ^ actual_head ^
              " instead of " ^ expected_head)
          else split width term []
      | NONE => if rare_source_identity aggregate term then [] else [term]
    end

  fun normalize_rare_source_arguments name formals located_args =
    let
      fun is_sequence_sort_argument ({term, ...} : located_term) =
        case Lib.total Term.dest_var term of
          SOME (marker, ty) => marker = "@cpc.sort" andalso
            (is_smtstr_type ty orelse listSyntax.is_list_type ty)
        | NONE => false
      val has_sequence_formal = List.exists
        (fn (_, _, source) => source = RareSourceSeq) formals
      val located_args =
        if has_sequence_formal andalso
           List.length located_args = List.length formals + 1 andalso
           is_sequence_sort_argument (List.last located_args)
        then List.take (located_args, List.length formals)
        else located_args
      val _ = List.length formals = List.length located_args orelse
        raise ERR name
          ("cvc5-1.3.4 RARE rule " ^ name ^
           " received the wrong argument count")
      fun wrong formal message = raise ERR name
        ("cvc5-1.3.4 RARE rule " ^ name ^ " formal " ^ formal ^ " " ^
         message)
      fun list_parts formal aggregate (located : located_term) =
        if rare_source_structured_wrapper located then
          (case Lib.total listSyntax.dest_list (#term located) of
             SOME parts => parts
           | NONE => wrong formal "has malformed CPC list metadata")
        else
          (rare_source_native_list name formal aggregate located,
           Term.type_of (#term located))
      fun prepare_seq_argument ((formal, kind, source), located : located_term) =
        if source <> RareSourceSeq then (NONE, NONE)
        else case kind of
          RareSourceTerm =>
            (if rare_source_structured_wrapper located then NONE
             else SOME (Term.type_of (#term located)), NONE)
        | RareSourceList aggregate =>
            let
              val parts as (elements, element_ty) =
                list_parts formal aggregate located
              val candidate = case elements of
                  [] => if Type.is_vartype element_ty then NONE
                        else SOME element_ty
                | first :: _ => SOME (Term.type_of first)
            in (candidate, SOME parts) end
        | RareSourceIndex => (NONE, NONE)
      val arguments = ListPair.zip (formals, located_args)
      val seq_arguments = List.map prepare_seq_argument arguments
      val seq_candidates = List.mapPartial #1 seq_arguments
      val seq_type = case seq_candidates of
          [] => NONE
        | first :: rest =>
            if List.all (fn candidate =>
                 Type.compare (first, candidate) = EQUAL) rest
            then SOME first
            else raise ERR name
              ("cvc5-1.3.4 RARE rule " ^ name ^
               " has inconsistent Seq carriers")
      fun expected_type source =
        case rare_source_fixed_type source of
          SOME ty => SOME ty
        | NONE => if source = RareSourceSeq then seq_type else NONE
      fun check_type formal source term =
        case expected_type source of
          NONE => ()
        | SOME expected =>
            if Type.compare (Term.type_of term, expected) = EQUAL then ()
            else wrong formal "has the wrong declared carrier"
      fun normalize
          (((formal, kind, source), located : located_term), (_, seq_parts)) =
        let
          val term = #term located
          val wrapper = rare_source_structured_wrapper located
        in
          case kind of
            RareSourceList aggregate =>
              let
                val (elements, element_ty) = case seq_parts of
                    SOME parts => parts
                  | NONE => list_parts formal aggregate located
                val carrier_ty = case expected_type source of
                    SOME ty => ty
                  | NONE =>
                      if Type.is_vartype element_ty then
                        wrong formal "has an untyped empty CPC list wrapper"
                      else element_ty
                val _ = List.all (fn element =>
                    Type.compare (Term.type_of element, carrier_ty) = EQUAL)
                    elements orelse
                  wrong formal "has mixed or wrong-carrier list elements"
                val _ = if Type.is_vartype element_ty orelse
                    Type.compare (element_ty, carrier_ty) = EQUAL then ()
                  else wrong formal
                    "has mixed or wrong-carrier list elements"
              in
                listSyntax.mk_list (elements, carrier_ty)
              end
          | RareSourceTerm =>
              if wrapper then
                wrong formal "must not be a CPC list wrapper"
              else (check_type formal source term; term)
          | RareSourceIndex =>
              if wrapper then
                wrong formal "must not be a CPC list wrapper"
              else (check_type formal source term; term)
        end
    in
      ListPair.map normalize (arguments, seq_arguments)
    end

  fun eval_rare_source_recipe name formals args expression =
    let
      val _ = List.length formals = List.length args orelse
        raise ERR name
          ("cvc5-1.3.4 RARE rule " ^ name ^
           " received the wrong argument count")
      val environment = ListPair.map
        (fn ((formal, kind, _), argument) => (formal, kind, argument))
        (formals, args)
      fun lookup formal =
        case List.find (fn (name, _, _) => name = formal) environment of
          SOME binding => binding
        | NONE => raise ERR name
            ("unknown formal " ^ formal ^ " in its declarative recipe")
      fun numeral token = intSyntax.mk_injected
        (numSyntax.mk_numeral (Library.parse_arbnum token))
      fun is_digits token =
        String.size token > 0 andalso
        List.all Char.isDigit (String.explode token)
      fun is_simple_string_literal token =
        String.size token >= 2 andalso String.sub (token, 0) = #"\"" andalso
        String.sub (token, String.size token - 1) = #"\""
      fun simple_string_literal token =
        SmtLib_String_Literal.mk_string_term
          (String.substring (token, 1, String.size token - 2))
      fun source_name operator operands =
        let
          val seq = List.exists
            (listSyntax.is_list_type o Term.type_of) operands
        in
          if not seq then operator
          else
            case Lib.assoc1 operator
                   SmtLib_Theories.Seq_Extensions.string_sequence_names of
              SOME (_, sequence_operator) => sequence_operator
            | NONE => operator
        end
      fun list_parts formal =
        let val (_, _, argument) = lookup formal in
          #1 (listSyntax.dest_list argument)
          handle Feedback.HOL_ERR _ => raise ERR name
            ("cvc5-1.3.4 RARE rule " ^ name ^ " list formal " ^ formal ^
             " lost its explicit CPC list wrapper")
        end
      fun identity operator expressions operands =
        let
          fun constant symbol =
            SmtLib_Parser.apply_term theory_tmdict symbol [] []
          fun binary_fold symbol first rest =
            List.foldl
              (fn (operand, accumulated) =>
                SmtLib_Parser.apply_term theory_tmdict symbol []
                  [accumulated, operand])
              first rest
          fun indexed_natural tm =
            numSyntax.dest_numeral (intSyntax.dest_injected tm)
            handle Feedback.HOL_ERR _ => raise ERR name
              ("cvc5-1.3.4 RARE rule " ^ name ^
               " requires literal natural re.loop indices")
          fun adjacent _ [_] = []
            | adjacent relation (left :: (rest as right :: _)) =
                relation left right :: adjacent relation rest
            | adjacent _ [] = []
          fun equality operands =
            if List.length operands < 2 then raise ERR name
              "declarative equality requires at least two operands"
            else if Type.compare
                (Term.type_of (List.hd operands), reglan_ty) =
                EQUAL then
              boolSyntax.list_mk_conj
                (adjacent (fn left => fn right =>
                   Term.list_mk_comb (reglan_equiv_tm, [left, right]))
                 operands)
            else SmtLib_Parser.apply_term theory_tmdict "=" [] operands
        in
        case (operator, operands) of
          ("=", operands) => equality operands
        | ("str.++", []) =>
            let
              fun carrier (RareAtom formal :: _) = #3 (lookup formal)
                | carrier (_ :: rest) = carrier rest
                | carrier [] = raise ERR name
                    "empty concat recipe has no carrier witness"
            in
              rare_source_empty (carrier expressions)
            end
        | ("seq.++", []) => raise ERR name
            "internal unnormalized Seq concat recipe"
        | ("and", []) => boolSyntax.T
        | ("or", []) => boolSyntax.F
        | ("str.++", [operand]) => operand
        | ("seq.++", [operand]) => operand
        | ("re.++", [operand]) => operand
        | ("re.union", [operand]) => operand
        | ("re.inter", [operand]) => operand
        | ("re.++", []) =>
            SmtLib_Parser.apply_term theory_tmdict "str.to_re" []
              [rare_source_empty
                (Term.mk_comb
                  (Term.prim_mk_const
                    {Thy = "smtstring", Name = "SmtStr"},
                   listSyntax.mk_nil numSyntax.num))]
        | ("re.union", []) => constant "re.none"
        | ("re.inter", []) => constant "re.all"
        | ("re.++", first :: rest) => binary_fold "re.++" first rest
        | ("re.union", first :: rest) =>
            binary_fold "re.union" first rest
        | ("re.inter", first :: rest) =>
            binary_fold "re.inter" first rest
        | ("re.loop", [lo, hi, re]) =>
            SmtLib_Parser.apply_term theory_tmdict "re.loop"
              [numSyntax.mk_numeral (indexed_natural lo),
               numSyntax.mk_numeral (indexed_natural hi)] [re]
        | ("re.^", [power, re]) =>
            SmtLib_Parser.apply_term theory_tmdict "re.^"
              [numSyntax.mk_numeral (indexed_natural power)] [re]
        | ("and", [operand]) => operand
        | ("or", [operand]) => operand
        | _ => SmtLib_Parser.apply_term theory_tmdict
            (source_name operator operands) [] operands
        end
      fun eval (RareAtom formal) =
            (case List.find (fn (candidate, _, _) => candidate = formal)
                 environment of
               SOME (_, RareSourceTerm, argument) => argument
             | SOME (_, RareSourceList _, _) => raise ERR name
                 ("list formal " ^ formal ^ " used outside a variadic head")
             | SOME (_, RareSourceIndex, argument) => argument
             | NONE =>
                 if formal = "true" then boolSyntax.T
                 else if formal = "false" then boolSyntax.F
                 else if is_simple_string_literal formal then
                   simple_string_literal formal
                 else if is_digits formal then numeral formal
                 else SmtLib_Parser.apply_term theory_tmdict
                   formal [] [])
        | eval (RareList
            [RareAtom "@seq.empty_of_type",
             RareList [RareAtom "@type_of", RareAtom formal]]) =
            rare_source_empty (#3 (lookup formal))
        | eval (RareList (RareAtom operator :: expressions)) =
            let
              fun operands [] = []
                | operands (RareAtom formal :: rest) =
                    (case List.find
                       (fn (candidate, _, _) => candidate = formal)
                       environment of
                       SOME (_, RareSourceList _, _) =>
                         list_parts formal @ operands rest
                     | _ => eval (RareAtom formal) :: operands rest)
                | operands (expression :: rest) =
                    eval expression :: operands rest
              val arguments = operands expressions
            in
              identity operator expressions arguments
            end
        | eval (RareList []) = raise ERR name
            "empty application in its declarative recipe"
        | eval _ = raise ERR name
            "non-atomic application head in its declarative recipe"
    in
      eval (parse_rare_source_sexp expression)
    end

  fun validate_rare_source_premises name
      ({formals, premises, ...} : rare_source_recipe) prems args =
    let
      val expected_premises = List.map
        (eval_rare_source_recipe name formals args) premises
      val supplied_premises = List.map Thm.concl prems
      val _ = ListPair.allEq (fn (expected, supplied) =>
          Term.aconv expected supplied)
          (expected_premises, supplied_premises) orelse
        raise ERR name
          ("cvc5-1.3.4 RARE rule " ^ name ^
           " premises do not match its declarative source recipe")
    in
      expected_premises
    end

  fun validate_rare_source_contract name
      (recipe as {formals, target, ...} : rare_source_recipe)
      prems args =
    let
      val expected_premises =
        validate_rare_source_premises name recipe prems args
      val expected = eval_rare_source_recipe name formals args target
    in
      {expected_premises = expected_premises, expected = expected}
    end

  fun replay_rare_source_recipe admit family name
      (recipe : rare_source_recipe) prems args =
    let
      val {expected_premises, expected} =
        validate_rare_source_contract name recipe prems args
      fun implication_target () =
        List.foldr boolSyntax.mk_imp expected expected_premises
      fun apply_implication theorem =
        List.foldl
          (fn (premise, theorem) =>
            Thm.MP theorem (Thm.ASSUME premise))
          theorem expected_premises
      fun prove_implication tactic =
        let
          val implication = implication_target ()
          val theorem = Tactical.TAC_PROOF (([], implication), tactic)
        in
          apply_implication theorem
        end
      fun owning_procedure () =
        let val implication = implication_target () in
          apply_implication
            (if SmtSeqProve.has_seq_type implication then
               SmtSeqProve.seq_prove_with_admission admit implication
            else SmtStringProve.string_prove intLib.ARITH_PROVE implication)
        end
      fun solve_word_equation () =
        apply_implication (SmtSeqEquations.prove (implication_target ()))
      fun missing_recipe () = raise ERR name
        ("cvc5-1.3.4 RARE rule " ^ name ^
         " has no fixed typed family proof recipe")
      val regex_context_theorems =
        [smtstringTheory.reglan_equiv_refl,
         smtstringTheory.reglan_equiv_sym,
         smtstringTheory.reglan_equiv_trans,
         smtstringTheory.reglan_concat_equiv,
         smtstringTheory.reglan_union_equiv,
         smtstringTheory.reglan_inter_equiv,
         smtstringTheory.reglan_star_equiv]
      fun regex_metis theorems =
        prove_implication (Tactical.THEN
          (bossLib.SIMP_TAC (bossLib.srw_ss())
             [boolTheory.EQ_CLAUSES, integerTheory.int_gt,
              integerTheory.int_ge],
           metisLib.METIS_TAC (regex_context_theorems @ theorems)))
      fun instantiate_exact theorem target =
        let val generic = Drule.SPEC_ALL theorem in
          Drule.INST_TY_TERM
            (Term.match_term (Thm.concl generic) target) generic
        end
      fun regex_concat_context base_theorems target =
        let
          fun base target =
            Lib.tryfind (fn theorem =>
              instantiate_exact theorem target
              handle Feedback.HOL_ERR _ =>
                instantiate_exact (Thm.SYM theorem) target)
              base_theorems
          fun prove left right =
            if Term.aconv left right then replay_reglan_refl left
            else
              let val target = Term.list_mk_comb
                (reglan_equiv_tm, [left, right])
              in
                base target
                handle Feedback.HOL_ERR _ =>
                  let
                    val (left_head, left_args) = boolSyntax.strip_comb left
                    val (right_head, right_args) = boolSyntax.strip_comb right
                    val _ = Term.same_const left_head right_head andalso
                      Term.same_const left_head ``reglan_concat`` orelse
                      raise ERR name
                        "semantic regex context is not respectful"
                    val (left_first, left_rest, right_first, right_rest) =
                      case (left_args, right_args) of
                        ([a, b], [c, d]) => (a, b, c, d)
                      | _ => raise ERR name
                          "semantic regex concat context has wrong arity"
                  in
                    Drule.MATCH_MP smtstringTheory.reglan_concat_equiv
                      (Thm.CONJ
                        (prove left_first right_first)
                        (prove left_rest right_rest))
                  end
              end
          val (left, right) = dest_reglan_equiv target
        in prove left right end
      fun regex_union_all target =
        let
          val (source, universal) = dest_reglan_equiv target
          fun prove tm =
            if Term.aconv tm universal then replay_reglan_refl universal
            else
              let
                val (head, operands) = boolSyntax.strip_comb tm
                val (left, right) =
                  if Term.same_const head ``reglan_union`` then
                    case operands of
                      [left, right] => (left, right)
                    | _ => raise ERR name
                        "semantic regex union context has wrong arity"
                  else raise ERR name
                    "semantic regex union context does not contain re.all"
                fun through_left () =
                  let
                    val lifted = Drule.MATCH_MP
                      smtstringTheory.reglan_union_equiv
                      (Thm.CONJ (prove left) (replay_reglan_refl right))
                    val middle = Term.list_mk_comb
                      (``reglan_union``, [universal, right])
                    val collapse_target = Term.list_mk_comb
                      (reglan_equiv_tm, [middle, universal])
                    val collapse = instantiate_exact
                      smtstringTheory.reglan_equiv_union_star_all_left
                      collapse_target
                  in replay_reglan_trans lifted collapse end
                fun through_right () =
                  let
                    val lifted = Drule.MATCH_MP
                      smtstringTheory.reglan_union_equiv
                      (Thm.CONJ (replay_reglan_refl left) (prove right))
                    val middle = Term.list_mk_comb
                      (``reglan_union``, [left, universal])
                    val collapse_target = Term.list_mk_comb
                      (reglan_equiv_tm, [middle, universal])
                    val collapse = instantiate_exact
                      smtstringTheory.reglan_equiv_union_star_all
                      collapse_target
                  in replay_reglan_trans lifted collapse end
              in
                through_left () handle Feedback.HOL_ERR _ => through_right ()
              end
        in prove source end
      fun regex_remove_identity operator identity congruence left_identity
          right_identity target =
        let
          fun normalize tm =
            if Term.aconv tm identity then (identity,
              replay_reglan_refl identity)
            else
              let
                val (head, operands) = boolSyntax.strip_comb tm
              in
                if Term.same_const head operator then
                  let
                    val (left, right) =
                      case operands of
                        [left, right] => (left, right)
                      | _ => raise ERR name
                          "semantic regex identity context has wrong arity"
                    val (left', left_thm) = normalize left
                    val (right', right_thm) = normalize right
                    val combined = Term.list_mk_comb
                      (operator, [left', right'])
                    val lifted = Drule.MATCH_MP congruence
                      (Thm.CONJ left_thm right_thm)
                    fun collapse theorem result =
                      let
                        val collapse_target = Term.list_mk_comb
                          (reglan_equiv_tm, [combined, result])
                        val collapse = instantiate_exact theorem
                          collapse_target
                      in (result, replay_reglan_trans lifted collapse) end
                  in
                    if Term.aconv left' identity then
                      collapse left_identity right'
                    else if Term.aconv right' identity then
                      collapse right_identity left'
                    else (combined, lifted)
                  end
                else (tm, replay_reglan_refl tm)
              end
          val (source, destination) = dest_reglan_equiv target
          val (source', source_thm) = normalize source
          val (destination', destination_thm) = normalize destination
          val _ = Term.aconv source' destination' orelse raise ERR name
            ("semantic regex identity normalization changed the target: " ^
             "source=" ^ Library.term_to_string source' ^
             "; destination=" ^ Library.term_to_string destination')
        in
          replay_reglan_trans source_thm
            (replay_reglan_sym destination_thm)
        end
      fun regex_inter_cstring () =
        let
          val premise = expose_true_equality
            (expect_one_premise name prems)
          val (string, source) =
            case boolSyntax.strip_comb (Thm.concl premise) of
              (head, [string, regex]) =>
                if Term.same_const head ``smt_in_re`` then (string, regex)
                else raise ERR name
                  "expected a regex-membership premise"
            | _ => raise ERR name "expected a regex-membership premise"
          val (target_source, singleton) = dest_reglan_equiv expected
          val _ = Term.aconv source target_source orelse raise ERR name
            "membership premise and regex equality use different languages"
          val expected_singleton = Term.mk_comb (``reglan_to_re``, string)
          val _ = Term.aconv singleton expected_singleton orelse raise ERR name
            "regex intersection target is not its singleton member"
          fun prove regex membership =
            if Term.aconv regex singleton then replay_reglan_refl singleton
            else
              let
                val (head, operands) = boolSyntax.strip_comb regex
                val (left, _) =
                  if Term.same_const head ``reglan_inter`` then
                    case operands of
                      [left, right] => (left, right)
                    | _ => raise ERR name
                        "regex intersection has wrong arity"
                  else raise ERR name
                    "regex intersection does not start with its singleton"
                val left_membership = Drule.MATCH_MP
                  smtstringTheory.smt_in_re_inter_left membership
                val left_equiv = prove left left_membership
              in
                Drule.MATCH_MP
                  smtstringTheory.reglan_equiv_inter_cstring_step
                  (Thm.CONJ membership left_equiv)
              end
        in prove source premise end
      fun regex_semantic_simp theorems =
        prove_implication (Tactical.THEN
          (bossLib.SIMP_TAC (bossLib.srw_ss())
             [boolTheory.EQ_CLAUSES, integerTheory.int_gt,
              integerTheory.int_ge, smtstringTheory.reglan_equiv_def,
              smtstringTheory.re_lang_def,
              smtstringTheory.smtstr_rep_def],
           Tactical.THEN
             (Tactic.CONV_TAC (Conv.DEPTH_CONV Drule.ETA_CONV),
              bossLib.SIMP_TAC (bossLib.srw_ss())
          ([smtstringTheory.reglan_dot_assoc,
            smtstringTheory.reglan_kstar_dot_comm,
            smtstringTheory.reglan_kstar_dot_subsume,
            smtstringTheory.reglan_kstar_idem,
            smtstringTheory.reglan_kstar_epsilon,
            smtstringTheory.reglan_kstar_none,
            smtstringTheory.reglan_kstar_drop_epsilon,
            smtstringTheory.reglan_kstar_allchar,
            smtstringTheory.reglan_kstar_allchar_sandwich,
            smtstringTheory.reglan_star_swap_suffix,
            smtstringTheory.reglan_star_swap_suffix_fun,
            smtstringTheory.reglan_star_repeat_suffix,
            smtstringTheory.reglan_star_repeat_suffix_fun,
            smtstringTheory.reglan_star_subsume_right_lang,
            smtstringTheory.reglan_star_subsume_left_lang,
            smtstringTheory.reglan_star_subsume_right_suffix,
            smtstringTheory.reglan_star_subsume_right_suffix_fun,
            Rewrite.REWRITE_RULE [smtstringTheory.re_lang_def]
              smtstringTheory.reglan_star_subsume_right_suffix_fun,
            smtstringTheory.reglan_star_subsume_left_suffix,
            smtstringTheory.reglan_star_subsume_left_suffix_fun,
            Rewrite.REWRITE_RULE [smtstringTheory.re_lang_def]
              smtstringTheory.reglan_star_subsume_left_suffix_fun,
            smtstringTheory.reglan_star_union_allchar_lang,
            Rewrite.REWRITE_RULE [smtstringTheory.re_lang_def]
              smtstringTheory.reglan_star_union_allchar_lang,
            smtstringTheory.reglan_concat_literals_suffix_fun,
            smtstringTheory.reglan_concat_literals_suffix_rep_fun,
            smtstringTheory.re_lang_wf] @ theorems))))
      fun regex_semantic_metis theorems =
        prove_implication (Tactical.THEN
          (bossLib.SIMP_TAC (bossLib.srw_ss())
             [boolTheory.EQ_CLAUSES, integerTheory.int_gt,
              integerTheory.int_ge, smtstringTheory.reglan_equiv_def,
              smtstringTheory.re_lang_def,
              smtstringTheory.smtstr_rep_def,
              smtstringTheory.smt_in_re_rep,
              smtstringTheory.reglan_kstar_allchar],
           Tactical.THEN
             (Tactic.CONV_TAC (Conv.DEPTH_CONV Drule.ETA_CONV),
              metisLib.METIS_TAC
                (smtstringTheory.re_lang_wf :: theorems))))
      fun regex_star_union_char () =
        prove_implication (Tactical.THEN
          (bossLib.SIMP_TAC (bossLib.srw_ss())
             [smtstringTheory.reglan_equiv_def,
              smtstringTheory.re_lang_def,
              smtstringTheory.reglan_kstar_allchar],
           Tactical.THEN
             (Tactic.CONV_TAC (Conv.DEPTH_CONV Drule.ETA_CONV),
              Tactical.THEN
                (Tactical.REPEAT Tactic.STRIP_TAC,
                 Tactical.THEN
                   (Tactic.MATCH_MP_TAC
                      smtstringTheory.reglan_kstar_allchar_sandwich,
                    Tactical.THENL
                      (Tactic.CONJ_TAC,
                       [Tactical.THEN
                          (Tactical.REPEAT Tactic.STRIP_TAC,
                           Tactical.THEN
                             (bossLib.FULL_SIMP_TAC
                                (bossLib.srw_ss()) [],
                              metisLib.METIS_TAC
                                [smtstringTheory.re_lang_wf])),
                        bossLib.SIMP_TAC (bossLib.srw_ss()) []]))))))
      fun regex_star_union_drop_epsilon () =
        prove_implication (Tactical.THEN
          (bossLib.SIMP_TAC (bossLib.srw_ss())
             [smtstringTheory.reglan_equiv_def,
              smtstringTheory.re_lang_def,
              smtstringTheory.smtstr_rep_def],
           Tactical.THEN
             (Tactic.CONV_TAC (Conv.DEPTH_CONV Drule.ETA_CONV),
              Tactical.THEN
                (Tactical.REPEAT Tactic.STRIP_TAC,
                 Tactical.THEN
                   (Tactic.MATCH_MP_TAC
                      smtstringTheory.reglan_kstar_epsilon_invariant,
                    metisLib.METIS_TAC [])))))
      fun regex_family_prove () =
        if name = "re-concat-star-subsume1" then
          regex_concat_context
            [smtstringTheory.reglan_equiv_star_subsume_right_context,
             smtstringTheory.reglan_equiv_star_subsume_right_suffix]
            expected
        else if name = "re-concat-star-subsume2" then
          regex_concat_context
            [smtstringTheory.reglan_equiv_star_subsume_left_context,
             smtstringTheory.reglan_equiv_star_subsume_left_suffix]
            expected
        else if name = "re-concat-star-swap" orelse
           name = "re-concat-star-repeat" orelse
           name = "re-concat-merge" then
          regex_semantic_simp []
        else if name = "re-star-union-char" then
          regex_star_union_char ()
        else if name = "re-star-union-drop-emp" then
          regex_star_union_drop_epsilon ()
        else if name = "re-union-all" then regex_union_all expected
        else if name = "re-inter-all" then
          regex_remove_identity ``reglan_inter``
            ``reglan_star reglan_allchar``
            smtstringTheory.reglan_inter_equiv
            smtstringTheory.reglan_equiv_inter_star_all_left
            smtstringTheory.reglan_equiv_inter_star_all expected
        else if name = "re-inter-cstring" then regex_inter_cstring ()
        else if name = "re-inter-cstring-neg" then
          regex_semantic_metis []
        else if name = "re-union-const-elim" then regex_metis
          [smtstringTheory.reglan_equiv_union_const]
        else if name = "re-star-none" then regex_metis
          [smtstringTheory.reglan_equiv_star_none]
        else if name = "re-star-emp" then regex_metis
          [smtstringTheory.reglan_equiv_star_epsilon]
        else if name = "re-star-star" then regex_metis
          [smtstringTheory.reglan_equiv_star_star]
        else if name = "re-range-refl" then regex_metis
          [smtstringTheory.reglan_equiv_range_refl]
        else if name = "re-range-emp" then regex_metis
          [smtstringTheory.reglan_equiv_range_empty]
        else if name = "re-range-non-singleton-1" then regex_metis
          [smtstringTheory.reglan_equiv_range_non_singleton_left]
        else if name = "re-range-non-singleton-2" then regex_metis
          [smtstringTheory.reglan_equiv_range_non_singleton_right]
        else if name = "re-loop-neg" then regex_metis
          [smtstringTheory.reglan_equiv_loop_empty]
        else if name = "re-all-elim" then regex_metis
          [smtstringTheory.reglan_equiv_all]
        else if name = "re-diff-elim" then regex_metis
          [smtstringTheory.reglan_equiv_diff]
        else if name = "re-opt-elim" then regex_metis
          [smtstringTheory.reglan_equiv_opt]
        else if name = "re-plus-elim" then regex_metis
          [smtstringTheory.reglan_equiv_plus]
        else if name = "re-repeat-elim" then regex_metis
          [smtstringTheory.reglan_equiv_power_loop]
        else missing_recipe ()
      fun seq_family_prove () =
        let
          open HolSmtTheory
          (* Recipes state Seq semantics independently of the parser's
             choice of named operators or their defining HOL expressions.
             Normalize that representation with checked definitions before
             running the fixed family proof. *)
          val prove_implication = fn tactic =>
            prove_implication (Tactical.THEN
              (Rewrite.PURE_REWRITE_TAC
                 [smt_seq_extract_def, smt_seq_at_def], tactic))
          fun simplify laws =
            prove_implication (bossLib.SIMP_TAC (bossLib.srw_ss ()) laws)
          fun simplify_eq laws = simplify (boolTheory.EQ_CLAUSES :: laws)
          fun metis laws = prove_implication (metisLib.METIS_TAC laws)
          fun full_false () =
            metis [rare_seq_contains_refl]
          fun extract_assumptions () =
            Tactic.RULE_ASSUM_TAC
              (Rewrite.REWRITE_RULE [Conv.GSYM smt_seq_extract_def])
          fun apply_extract_with extra law =
            prove_implication (Tactical.EVERY
              (Tactical.REPEAT Tactic.STRIP_TAC :: extra @
               [Rewrite.PURE_REWRITE_TAC [Conv.GSYM smt_seq_extract_def],
                Tactic.MATCH_MP_TAC law,
                bossLib.FULL_SIMP_TAC (bossLib.srw_ss ())
                  [integerTheory.int_ge]]))
          val apply_extract = apply_extract_with []
          fun replace_find finish =
            prove_implication (Tactical.EVERY
              [Tactical.REPEAT Tactic.STRIP_TAC,
               extract_assumptions (),
               Q.PAT_X_ASSUM
                 `rare_tpre = smt_seq_extract rare_t 0
                    (smt_seq_indexof rare_t rare_s 0)`
                 Tactic.SUBST_ALL_TAC,
               Q.PAT_X_ASSUM
                 `rare_tpost = smt_seq_extract rare_t
                    (smt_seq_indexof rare_t rare_s 0 + &(LENGTH rare_s))
                    (&(LENGTH rare_t))`
                 Tactic.SUBST_ALL_TAC,
               finish])
          fun empty_start () =
            simplify
              [integerTheory.int_ge, smt_seq_extract_body_empty_start,
               smt_seq_extract_body_empty_start_neg]
        in
          case name of
            "str-eq-ctn-false" =>
            metis
              [boolTheory.EQ_CLAUSES, listTheory.APPEND_ASSOC,
               rich_listTheory.IS_SUBLIST_APPEND]
          | "str-eq-ctn-full-false1" => full_false ()
          | "str-eq-ctn-full-false2" => full_false ()
          | "seq-rev-rev" => simplify [listTheory.REVERSE_REVERSE]
          | "str-substr-concat1" =>
            metis
              [boolTheory.EQ_CLAUSES, integerTheory.int_ge,
               smt_seq_extract_body_concat_left_bound2]
          | "str-substr-empty-range" =>
            simplify_eq [integerTheory.int_ge, smt_seq_extract_def]
          | "str-substr-empty-str" =>
            simplify [listTheory.LENGTH_EQ_0, smt_seq_extract_def]
          | "str-substr-eq-empty" =>
            prove_implication (Tactical.EVERY
              [Tactical.REPEAT Tactic.STRIP_TAC,
               bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
                 [boolTheory.EQ_CLAUSES, integerTheory.int_gt,
                  Conv.GSYM smt_seq_extract_def],
               Tactic.MATCH_MP_TAC smt_seq_extract_zero_empty_iff,
               bossLib.ASM_SIMP_TAC (bossLib.srw_ss())
                 [integerTheory.INT_NOT_LE],
               intLib.ARITH_TAC])
          | "str-substr-full-eq" => simplify [smt_seq_extract_body_full_eq]
          | "str-at-elim" =>
            let
              val generic = smt_seq_at_extract
            in
              (Drule.INST_TY_TERM
                 (Term.match_term (Thm.concl generic) expected) generic
               handle Feedback.HOL_ERR _ =>
                 let val symmetric = Thm.SYM generic in
                   Drule.INST_TY_TERM
                     (Term.match_term (Thm.concl symmetric) expected)
                     symmetric
                 end)
            end
          | "str-substr-empty-start" => empty_start ()
          | "str-substr-empty-start-neg" => empty_start ()
          | "str-substr-substr-start-geq-len" =>
            simplify
              [integerTheory.int_ge, smt_seq_extract_body_nested_empty_start]
          | "str-substr-z-eq-empty-leq" =>
            simplify [integerTheory.int_le, smt_seq_extract_body_zero_eq_empty]
          | "str-substr-eq-empty-leq-len" =>
            simplify
              [integerTheory.int_ge, integerTheory.int_gt,
               integerTheory.int_le, smt_seq_extract_body_eq_empty_length]
          | "str-update-in-first-concat" =>
            metis
              [integerTheory.int_ge, integerTheory.int_lt,
               listTheory.APPEND_ASSOC, smt_seq_extract_def,
               smt_seq_update_concat_first]
          | "str-concat-clash-rev" =>
            simplify_eq
              [integerTheory.INT_INJ,
               Thm.CONJUNCT2 listTheory.APPEND_11_LENGTH]
          | "str-concat-unify-rev" => simplify [listTheory.APPEND_ASSOC]
          | "str-concat-clash" =>
            metis
              [boolTheory.EQ_CLAUSES, integerTheory.INT_INJ,
               listTheory.APPEND_ASSOC, list_append_neq_same_length]
          | "str-concat-clash2" =>
            prove_implication (Tactic.MATCH_ACCEPT_TAC
              list_neq_append2_same_int_length)
          | "str-concat-clash2-rev" =>
            prove_implication (Tactic.MATCH_ACCEPT_TAC
              list_neq_prepend2_same_int_length)
          | "str-concat-unify" => simplify [listTheory.APPEND_ASSOC]
          | "str-suffixof-elim" =>
            simplify
              [integerTheory.INT_SUB, smt_seq_extract_def,
               smt_seq_suffix_extract]
          | "str-suffixof-eq" =>
            simplify [integerTheory.int_ge, list_suffix_equal_length]
          | "str-suffixof-one" => simplify [list_suffix_length_one]
          | "str-substr-combine1" =>
            apply_extract smt_seq_extract_combine_right
          | "str-substr-combine2" =>
            apply_extract smt_seq_extract_combine_left
          | "str-substr-combine3" =>
            apply_extract_with [extract_assumptions ()]
              smt_seq_extract_combine_inner_bound
          | "str-substr-combine4" =>
            apply_extract_with [extract_assumptions ()]
              smt_seq_extract_combine_actual_bound
          | "str-substr-concat2" =>
            metis
              [boolTheory.EQ_CLAUSES, integerTheory.int_ge,
               listTheory.APPEND_ASSOC, smt_seq_extract_def,
               smt_seq_extract_drop_prefix]
          | "str-substr-replace" =>
            prove_implication (Tactical.EVERY
              [Tactical.REPEAT Tactic.STRIP_TAC,
               Rewrite.PURE_REWRITE_TAC [Conv.GSYM smt_seq_extract_def],
               Tactic.MATCH_MP_TAC smt_seq_extract_replace_len_one,
               bossLib.FULL_SIMP_TAC (bossLib.srw_ss()) []])
          | "str-substr-full" =>
            apply_extract smt_seq_extract_full
          | "str-substr-ctn-contra" =>
            prove_implication (Tactical.EVERY
              [Tactical.REPEAT Tactic.STRIP_TAC,
               Rewrite.PURE_REWRITE_TAC [Conv.GSYM smt_seq_extract_def],
               bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
                 [boolTheory.EQ_CLAUSES, smt_seq_extract_contains_contra]])
          | "str-substr-ctn" =>
            prove_implication (Tactical.THEN
              (Rewrite.PURE_REWRITE_TAC
                 [Conv.GSYM smt_seq_extract_def],
               bossLib.SIMP_TAC (bossLib.srw_ss())
                 [smt_seq_extract_sublist]))
          | "str-substr-char-start-eq-len" =>
            prove_implication (Tactical.THEN
              (Rewrite.PURE_REWRITE_TAC
                 [Conv.GSYM smt_seq_extract_def],
               bossLib.SIMP_TAC (bossLib.srw_ss())
                 [boolTheory.EQ_CLAUSES, integerTheory.int_ge,
                  smt_seq_extract_short_self_count]))
          | "str-substr-len-include" =>
            apply_extract smt_seq_extract_concat_left_bound2
          | "str-substr-len-include-pre" =>
            prove_implication (Tactical.EVERY
              [Tactical.REPEAT Tactic.STRIP_TAC,
               Rewrite.PURE_REWRITE_TAC
                 [Conv.GSYM listTheory.APPEND_ASSOC,
                  Conv.GSYM smt_seq_extract_def],
               Tactic.MATCH_MP_TAC smt_seq_extract_concat_prefix_bound,
               bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
                 [integerTheory.int_ge]])
          | "str-substr-len-norm" =>
            apply_extract smt_seq_extract_count_normalize
          | "str-replace-dual-ctn" =>
            simplify_eq [smt_seq_replace_preserves_contains]
          | "str-replace-dual-ctn-false" =>
            simplify_eq [smt_seq_replace_avoids_outer]
          | "str-replace-self-ctn-simp" =>
            simplify [smt_seq_replace_pattern_self_contains]
          | "str-replace-emp-ctn-src" =>
            simplify [smt_seq_replace_empty_source_contains]
          | "str-contains-repl-char" =>
            simplify_eq [smt_seq_replace_contains_len_one]
          | "str-contains-repl-self-tgt-char" =>
            simplify [smt_seq_replace_self_contains_len_one]
          | "str-contains-repl-self" =>
            simplify [smt_seq_replace_self_contains]
          | "str-contains-repl-tgt" =>
            simplify [smt_seq_replace_contains_replacement]
          | "str-repl-repl-len-id" =>
            simplify_eq [integerTheory.int_ge, smt_seq_replace_self_target]
          | "str-repl-repl-src-tgt-no-ctn" =>
            simplify_eq [smt_seq_replace_nested_source_target_absent]
          | "str-repl-repl-tgt-self" =>
            simplify [smt_seq_replace_nested_target_self]
          | "str-repl-repl-tgt-no-ctn" =>
            simplify_eq [smt_seq_replace_nested_target_absent]
          | "str-repl-repl-src-self" =>
            simplify [smt_seq_replace_nested_source_self]
          | "str-repl-repl-src-inv-no-ctn1" =>
            simplify_eq [smt_seq_replace_nested_source_inverse_absent1]
          | "str-repl-repl-src-inv-no-ctn2" =>
            simplify_eq [smt_seq_replace_nested_source_inverse_absent2]
          | "str-repl-repl-src-inv-no-ctn3" =>
            simplify_eq [smt_seq_replace_nested_source_inverse_absent3]
          | "str-repl-repl-dual-self" =>
            simplify [smt_seq_replace_nested_dual_self]
          | "str-repl-repl-dual-ite1" =>
            simplify_eq [smt_seq_replace_nested_dual_ite1]
          | "str-repl-repl-dual-ite2" =>
            simplify_eq [smt_seq_replace_nested_dual_ite2]
          | "str-repl-repl-lookahead-id-simp" =>
            prove_implication (Tactical.EVERY
              [Tactical.REPEAT Tactic.STRIP_TAC,
               Tactic.MATCH_MP_TAC smt_seq_replace_nested_lookahead_id_simp,
               bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
                 [boolTheory.EQ_CLAUSES, integerTheory.int_ge]])
          | "str-replace-self" => simplify [smt_seq_replace_self]
          | "str-replace-id" => simplify [smt_seq_replace_id]
          | "str-replace-prefix" =>
            metis [smt_seq_replace_prefix, listTheory.APPEND_ASSOC]
          | "str-replace-no-contains" => simplify_eq [smt_seq_replace_absent]
          | "str-replace-find-base" =>
            replace_find (Tactical.THEN
              (Tactic.MATCH_MP_TAC smt_seq_replace_find,
               bossLib.FULL_SIMP_TAC boolSimps.bool_ss
                 [boolTheory.EQ_CLAUSES, integerTheory.int_ge]))
          | "str-replace-find-first-concat" =>
            replace_find (metisLib.METIS_TAC
              [boolTheory.EQ_CLAUSES, integerTheory.int_ge,
               smt_seq_replace_find_append, listTheory.APPEND_ASSOC])
          | "str-replace-empty" => simplify [smt_seq_replace_empty]
          | "str-replace-one-pre" =>
            metis
              [integerTheory.INT_INJ, smt_seq_replace_repeated_segment_suffix,
               listTheory.APPEND_ASSOC]
          | "str-replace-find-pre" =>
            metis [smt_seq_replace_known_match_suffix, listTheory.APPEND_ASSOC]
          | "str-replace-all-no-contains" =>
            simplify_eq [smt_seq_replace_all_absent]
          | "str-replace-all-empty" => simplify [smt_seq_replace_all_empty]
          | "str-replace-all-id" => simplify [smt_seq_replace_all_id]
          | "str-replace-all-self" => simplify_eq [smt_seq_replace_all_self]
          | "str-eq-repl-self-emp" => simplify [smt_seq_replace_self_empty_eq]
          | "str-eq-repl-self-src" => simplify [smt_seq_replace_self_source_eq]
          | "str-eq-repl-no-change" =>
            simplify_eq [smt_seq_replace_no_change_eq]
          | "str-eq-repl-tgt-eq-len" =>
            simplify [smt_seq_replace_target_equal_length_eq]
          | "str-eq-repl-len-one-emp-prefix" =>
            simplify [smt_seq_replace_empty_result_len_one]
          | "str-eq-repl-emp-tgt-nemp" =>
            simplify_eq [smt_seq_replace_empty_result_nonempty]
          | "str-eq-repl-nemp-src-emp" =>
            simplify_eq [smt_seq_replace_empty_source_nonempty]
          | "str-indexof-self" => simplify [smt_seq_indexof_self]
          | "str-indexof-no-contains" =>
            prove_implication (Tactical.EVERY
              [Tactical.REPEAT Tactic.STRIP_TAC,
               extract_assumptions (),
               bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
                 [boolTheory.EQ_CLAUSES, smt_seq_indexof_no_contains]])
          | "str-indexof-contains-pre" =>
            prove_implication (Tactical.EVERY
              [Tactical.REPEAT Tactic.STRIP_TAC,
               extract_assumptions (),
               Tactic.MATCH_MP_TAC smt_seq_indexof_concat_contains2,
               bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
                 [boolTheory.EQ_CLAUSES, integerTheory.int_gt]])
          | "str-indexof-contains-concat-pre" =>
            metis
              [smt_seq_indexof_known_occurrence_suffix,
               listTheory.APPEND_ASSOC]
          | "str-indexof-find-emp" =>
            simplify_eq [integerTheory.int_ge, smt_seq_indexof_empty]
          | "str-indexof-eq-irr" =>
            prove_implication (Tactical.EVERY
              [Tactical.REPEAT Tactic.STRIP_TAC,
               extract_assumptions (),
               bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
                 [boolTheory.EQ_CLAUSES, integerTheory.int_le,
                  smt_seq_indexof_suffix_equal]])
          | "str-indexof-oob" => owning_procedure ()
          | "str-indexof-oob2" => owning_procedure ()
          | "seq-len-rev" => owning_procedure ()
          | "seq-rev-concat" => owning_procedure ()
          | "seq-len-unit" => owning_procedure ()
          | "seq-nth-unit" => owning_procedure ()
          | "seq-rev-unit" => owning_procedure ()
          | _ => missing_recipe ()
        end
      fun source_uses_hol_sequence () =
        List.exists
          (fn (((_, kind, source), argument)) =>
            if source <> RareSourceSeq then false
            else case kind of
              RareSourceTerm =>
                listSyntax.is_list_type (Term.type_of argument)
            | RareSourceList _ =>
                listSyntax.is_list_type (Term.type_of argument) andalso
                listSyntax.is_list_type
                  (listSyntax.dest_list_type (Term.type_of argument))
            | RareSourceIndex => false)
          (ListPair.zip (#formals recipe, args))
      fun family_prove () =
        let
          open smtstringTheory
          fun simplify laws =
            prove_implication (bossLib.SIMP_TAC (bossLib.srw_ss ()) laws)
          fun simplify_eq laws = simplify (boolTheory.EQ_CLAUSES :: laws)
          fun metis laws = prove_implication (metisLib.METIS_TAC laws)
          fun full_false () =
            metis [smtstr_contains_refl]
          fun substring_arith law =
            prove_implication (Tactical.EVERY
              [bossLib.SIMP_TAC (bossLib.srw_ss ()) [boolTheory.EQ_CLAUSES],
               Tactical.REPEAT Tactic.STRIP_TAC,
               Tactic.MATCH_MP_TAC law, intLib.ARITH_TAC])
          fun leq_concat () =
            metis
              [boolTheory.EQ_CLAUSES, smtstr_le_refl, smtstr_le_common_prefix,
               smtstr_le_equal_length_tail, smtstr_concat_assoc]
          fun empty_or_inter () =
            simplify [smt_in_re_def, boolTheory.CONJ_ASSOC]
        in
          if source_uses_hol_sequence () then
            seq_family_prove ()
          else case family of
            RareConcatEquality =>
              (case name of
                  "str-eq-ctn-false" =>
                  prove_implication (Tactical.THEN
                    (bossLib.SIMP_TAC (bossLib.srw_ss())
                       [boolTheory.EQ_CLAUSES,
                        smtstr_contains_refl],
                     metisLib.METIS_TAC
                       [smtstr_contains_decompose,
                        smtstr_concat_assoc]))
                | "str-eq-ctn-full-false1" => full_false ()
                | "str-eq-ctn-full-false2" => full_false ()
                | "str-eq-len-false" => metis []
                | "str-update-in-first-concat" =>
                  prove_implication (bossLib.FULL_SIMP_TAC
                    (bossLib.srw_ss())
                    [boolTheory.EQ_CLAUSES, integerTheory.int_ge,
                     integerTheory.int_lt,
                     smtstr_concat_assoc,
                     smtstr_update_concat_first])
                | "str-concat-clash-rev" =>
                  simplify_eq
                    [smtstr_concat_assoc, smtstr_concat_equal_suffix_lengths]
                | "str-concat-unify-rev" =>
                  simplify [smtstr_concat_assoc, smtstr_concat_right_cancel]
                | "str-concat-clash" =>
                  simplify_eq
                    [smtstr_concat_assoc, smtstr_concat_equal_prefix_lengths]
                | "str-concat-clash2" =>
                  simplify_eq
                    [smtstr_concat_assoc,
                     smtstr_equal_concat_same_prefix_length]
                | "str-concat-clash2-rev" =>
                  simplify_eq
                    [smtstr_concat_assoc,
                     smtstr_equal_concat_same_suffix_length]
                | "str-concat-unify" =>
                  simplify [smtstr_concat_assoc, smtstr_concat_left_cancel]
                | "str-leq-concat-false" => leq_concat ()
                | "str-leq-concat-true" => leq_concat ()
                | "str-leq-concat-base-1" =>
                  metis
                    [boolTheory.EQ_CLAUSES, smtstr_le_equal_length_left_tail,
                     smtstr_concat_assoc]
                | "str-leq-concat-base-2" =>
                  metis
                    [boolTheory.EQ_CLAUSES, smtstr_le_equal_length_right_tail,
                     smtstr_concat_assoc]
                | "str-to-int-concat-neg-one" =>
                  metis
                    [boolTheory.EQ_CLAUSES, smtstr_len_eq_zero,
                     smtstr_to_int_concat_nondigit, smtstr_concat_assoc]
                | _ => missing_recipe ())
          | RareSubstringSuffix =>
              (case name of
                  "str-at-elim" =>
                  (case args of
                     [sequence, index] =>
                       let
                         val law = if is_smtstr_type (Term.type_of sequence)
                           then smtstr_at_def
                           else HolSmtTheory.smt_seq_at_extract
                         val theorem = Drule.SPECL [sequence, index] law
                         val symmetric = Thm.SYM theorem
                       in
                         if Term.aconv (Thm.concl theorem) expected
                         then theorem
                         else if Term.aconv (Thm.concl symmetric) expected
                         then symmetric
                         else raise ERR name "at/extract theorem did not match"
                       end
                   | _ => raise ERR name
                       "expected sequence and index source arguments")
                | "str-substr-concat1" =>
                  simplify_eq
                    [integerTheory.int_ge, smtstr_substr_concat_left_bound,
                     smtstr_concat_assoc]
                | "str-substr-empty-range" =>
                  simplify_eq [integerTheory.int_ge, smtstr_substr_def]
                | "str-substr-empty-str" =>
                  simplify [smtstr_len_eq_zero, smtstr_substr_def]
                | "str-substr-eq-empty" =>
                  simplify_eq
                    [integerTheory.int_gt, smtstr_substr_zero_empty_iff]
                | "str-substr-full-eq" => metis [smtstr_substr_full]
                | "str-suffixof-elim" => simplify_eq [smtstr_suffixof_substr]
                | "str-suffixof-eq" =>
                  prove_implication (Tactical.EVERY
                    [Tactical.REPEAT Tactic.STRIP_TAC,
                     bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
                       [boolTheory.EQ_CLAUSES, integerTheory.int_ge],
                     metisLib.METIS_TAC [smtstr_suffixof_length_bound]])
                | "str-suffixof-one" =>
                  metis [boolTheory.EQ_CLAUSES, smtstr_suffixof_length_one]
                | "str-substr-empty-start" =>
                  substring_arith smtstr_substr_empty_start
                | "str-substr-empty-start-neg" =>
                  prove_implication (Tactical.EVERY
                    [bossLib.SIMP_TAC (bossLib.srw_ss())
                      [boolTheory.EQ_CLAUSES],
                     Tactical.REPEAT Tactic.STRIP_TAC,
                     Tactic.MATCH_MP_TAC smtstr_substr_empty_start_neg,
                     bossLib.ASM_SIMP_TAC (bossLib.srw_ss()) []])
                | "str-substr-substr-start-geq-len" =>
                  substring_arith smtstr_substr_nested_empty
                | "str-substr-z-eq-empty-leq" =>
                  metis [smtstr_substr_zero_eq_empty]
                | "str-substr-eq-empty-leq-len" =>
                  prove_implication (Tactical.EVERY
                    [Tactical.REPEAT Tactic.STRIP_TAC,
                     bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
                       [boolTheory.EQ_CLAUSES],
                     Tactic.irule smtstr_substr_eq_empty,
                     bossLib.FULL_SIMP_TAC (bossLib.srw_ss()) [],
                     intLib.ARITH_TAC])
                | "str-substr-combine1" =>
                  prove_implication (Tactical.EVERY
                    [bossLib.SIMP_TAC (bossLib.srw_ss())
                      [boolTheory.EQ_CLAUSES, smtstr_concat_assoc],
                     Tactical.REPEAT Tactic.STRIP_TAC,
                     Tactic.MATCH_MP_TAC smtstr_substr_combine_right,
                     intLib.ARITH_TAC])
                | "str-substr-combine2" =>
                  substring_arith smtstr_substr_combine_left
                | "str-substr-combine3" =>
                  substring_arith smtstr_substr_combine_inner_bound
                | "str-substr-combine4" =>
                  substring_arith smtstr_substr_combine_actual_bound
                | "str-substr-concat2" =>
                  metis
                    [boolTheory.EQ_CLAUSES, integerTheory.int_ge,
                     smtstr_concat_assoc, smtstr_substr_drop_prefix]
                | "str-substr-full" =>
                  simplify_eq [integerTheory.int_ge, smtstr_substr_full_bound]
                | "str-substr-ctn" => simplify [smtstr_contains_substr]
                | "str-substr-ctn-contra" =>
                  simplify_eq [smtstr_substr_contains_contra]
                | "str-substr-char-start-eq-len" =>
                  simplify_eq
                    [integerTheory.int_ge, smtstr_len_eq_zero,
                     smtstr_substr_short_self_count]
                | "str-substr-len-include" =>
                  simplify_eq
                    [integerTheory.int_ge, smtstr_substr_concat_left_bound,
                     smtstr_concat_assoc]
                | "str-substr-len-include-pre" =>
                  simplify_eq
                    [integerTheory.int_ge, smtstr_substr_concat_prefix_bound,
                     smtstr_concat_assoc]
                | "str-substr-len-norm" =>
                  simplify_eq
                    [integerTheory.int_ge, smtstr_substr_count_normalize]
                | _ => missing_recipe ())
          | RareReplace =>
              (case name of
                  "str-replace-self" => simplify [smtstr_replace_self]
                | "str-replace-id" => simplify [smtstr_replace_id]
                | "str-replace-no-contains" =>
                  simplify_eq [smtstr_replace_absent]
                | "str-replace-prefix" =>
                  simplify [smtstr_replace_prefix, smtstr_concat_assoc]
                | "str-replace-empty" =>
                  simplify [smtstr_len_eq_zero, smtstr_replace_empty]
                | "str-replace-all-no-contains" =>
                  simplify_eq [smtstr_replace_all_absent]
                | "str-replace-all-empty" =>
                  simplify [smtstr_replace_all_empty]
                | "str-replace-all-id" => simplify [smtstr_replace_all_id]
                | "str-replace-all-self" =>
                  simplify_eq [smtstr_replace_all_self]
                | "str-replace-re-none" => simplify [smtstr_replace_re_none]
                | "str-replace-re-all-none" =>
                  simplify [smtstr_replace_re_all_none]
                | "str-replace-dual-ctn" =>
                  simplify [smtstr_replace_preserves_contains]
                | "str-replace-dual-ctn-false" =>
                  simplify [smtstr_replace_avoids_outer]
                | "str-replace-self-ctn-simp" =>
                  simplify [smtstr_replace_pattern_self_contains]
                | "str-replace-emp-ctn-src" =>
                  simplify [smtstr_replace_empty_source_contains]
                | "str-contains-repl-char" =>
                  simplify [smtstr_replace_contains_len_one]
                | "str-contains-repl-self-tgt-char" =>
                  simplify [smtstr_replace_self_contains_len_one]
                | "str-contains-repl-self" =>
                  simplify [smtstr_replace_self_contains]
                | "str-contains-repl-tgt" =>
                  simplify [smtstr_replace_contains_replacement]
                | "str-repl-repl-len-id" =>
                  simplify_eq [integerTheory.int_ge,
                   smtstr_replace_self_target]
                | "str-repl-repl-src-tgt-no-ctn" =>
                  simplify_eq [smtstr_replace_nested_source_target_absent]
                | "str-repl-repl-tgt-self" =>
                  simplify [smtstr_replace_nested_target_self]
                | "str-repl-repl-tgt-no-ctn" =>
                  simplify_eq [smtstr_replace_nested_target_absent]
                | "str-repl-repl-src-self" =>
                  simplify [smtstr_replace_nested_source_self]
                | "str-repl-repl-src-inv-no-ctn1" =>
                  simplify_eq [smtstr_replace_nested_source_inverse_absent1]
                | "str-repl-repl-src-inv-no-ctn2" =>
                  simplify_eq [smtstr_replace_nested_source_inverse_absent2]
                | "str-repl-repl-src-inv-no-ctn3" =>
                  simplify_eq [smtstr_replace_nested_source_inverse_absent3]
                | "str-repl-repl-dual-self" =>
                  simplify [smtstr_replace_nested_dual_self]
                | "str-repl-repl-dual-ite1" =>
                  simplify_eq [smtstr_replace_nested_dual_ite1]
                | "str-repl-repl-dual-ite2" =>
                  simplify_eq [smtstr_replace_nested_dual_ite2]
                | "str-repl-repl-lookahead-id-simp" =>
                  prove_implication
                    (Tactical.THEN
                      (bossLib.SIMP_TAC (bossLib.srw_ss())
                         [boolTheory.EQ_CLAUSES, integerTheory.int_ge],
                       Tactical.THEN
                        (Tactical.REPEAT Tactic.strip_tac,
                         Tactical.THEN
                          (Tactic.irule
                           smtstr_replace_nested_lookahead_id_simp,
                           bossLib.simp []))))
                | "str-substr-replace" =>
                  simplify [smtstr_substr_replace_len_one]
                | "str-replace-find-base" =>
                  simplify_eq
                    [integerTheory.int_ge, smtstr_replace_find,
                     smtstr_concat_assoc]
                | "str-replace-find-first-concat" =>
                  simplify_eq
                    [integerTheory.int_ge, smtstr_indexof_zero_nonnegative,
                     smtstr_replace_concat_after_match, smtstr_replace_find,
                     smtstr_concat_assoc]
                | "str-replace-find-pre" =>
                  simplify
                    [smtstr_replace_concat_after_match, smtstr_contains_concat,
                     smtstr_contains_refl, smtstr_concat_assoc]
                | "str-replace-one-pre" =>
                  simplify
                    [smtstr_replace_concat_contained_suffix,
                     smtstr_contains_concat, smtstr_contains_refl,
                     smtstr_concat_assoc]
                | "str-eq-repl-self-emp" =>
                  simplify [smtstr_replace_self_empty_eq]
                | "str-eq-repl-self-src" =>
                  simplify [smtstr_replace_self_source_eq]
                | "str-eq-repl-no-change" =>
                  simplify_eq [smtstr_replace_no_change_eq]
                | "str-eq-repl-tgt-eq-len" =>
                  simplify_eq [smtstr_replace_target_equal_length_eq]
                | "str-eq-repl-len-one-emp-prefix" =>
                  simplify [smtstr_replace_empty_result_len_one]
                | "str-eq-repl-emp-tgt-nemp" =>
                  simplify_eq [smtstr_replace_empty_result_nonempty]
                | "str-eq-repl-nemp-src-emp" =>
                  simplify_eq [smtstr_replace_empty_source_nonempty]
                | _ => missing_recipe ())
          | RareIndexof =>
              (case name of
                  "str-indexof-self" => simplify [smtstr_indexof_self]
                | "str-indexof-no-contains" =>
                  simplify_eq [smtstr_indexof_no_contains]
                | "str-indexof-oob" =>
                  simplify_eq [integerTheory.int_gt, smtstr_indexof_oob]
                | "str-indexof-oob2" =>
                  simplify_eq
                    [integerTheory.int_gt, smtstr_indexof_negative_start]
                | "str-indexof-find-emp" =>
                  simplify_eq [integerTheory.int_ge, smtstr_indexof_empty]
                | "str-indexof-contains-pre" =>
                  simplify_eq
                    [integerTheory.int_gt, smtstr_indexof_concat_contains,
                     smtstr_concat_assoc]
                | "str-indexof-contains-concat-pre" =>
                  metis
                    [smtstr_indexof_concat_occurrence_right,
                     smtstr_concat_assoc]
                | "str-indexof-eq-irr" =>
                  simplify_eq [integerTheory.int_le,
                   smtstr_indexof_suffix_equal]
                | _ => missing_recipe ())
          | RareRegexStar => regex_family_prove ()
          | RareConversionOrder =>
              (case name of
                  "str-is-digit-elim" =>
                  apply_implication (law_instance
                    smtstr_is_digit_elim (implication_target ()))
                | "str-lt-elim" =>
                  apply_implication (law_instance
                    smtstr_lt_elim (implication_target ()))
                | "str-leq-empty" => simplify [smtstr_le_empty_left]
                | "str-leq-empty-eq" => simplify [smtstr_le_empty_right]
                | "str-from-int-no-ctn-nondigit" =>
                  simplify_eq [smtstr_from_int_no_nondigit_substring]
                | _ => missing_recipe ())
          | RareRegexOther => regex_family_prove ()
          | RareRegexMembership =>
              (case name of
                  "str-in-re-range-elim" => simplify [smt_in_re_range_elim]
                | "re-in-empty" => empty_or_inter ()
                | "str-in-re-inter-elim" => empty_or_inter ()
                | "re-in-sigma" => simplify [smt_in_re_allchar_len]
                | "re-in-sigma-star" => simplify [smt_in_re_star_allchar]
                | "str-in-re-contains" => simplify [smt_in_re_allchar_contains]
                | "str-in-re-from-int-nemp-dig-range" =>
                  simplify_eq
                    [integerTheory.int_ge, smt_in_re_plus_digit,
                     smtstr_from_int_nonempty, smtstr_from_int_digits]
                | "str-in-re-from-int-dig-range" =>
                  simplify [smt_in_re_star_digit, smtstr_from_int_digits]
                | "re-in-cstring" => owning_procedure ()
                | "re-in-comp" => owning_procedure ()
                | "str-in-re-union-elim" => owning_procedure ()
                | _ => missing_recipe ())
          | RareSequence =>
              (case name of
                  "seq-rev-rev" => simplify [smtstr_rev_rev]
                | "seq-len-rev" => simplify [smtstr_len_rev]
                | "seq-rev-concat" => simplify [smtstr_rev_concat]
                | "seq-len-unit" => owning_procedure ()
                | "seq-nth-unit" => owning_procedure ()
                | "seq-rev-unit" => owning_procedure ()
                | _ => missing_recipe ())
          | _ => missing_recipe ()
        end
      val theorem =
        (if name = "str-concat-unify-base" orelse
            name = "str-concat-unify-base-rev"
         then solve_word_equation () else family_prove ())
        handle Feedback.HOL_ERR holerr =>
          raise ERR name
            ("cvc5-1.3.4 RARE rule " ^ name ^
             " did not prove its exact declarative source recipe: " ^
             Feedback.message_of holerr)
    in
      discharge_rare_inventory_contract name prems theorem
    end

  fun validate_rare_inventory_contract name prems conclusion synthesized =
    let
      val declared = case conclusion of
          SOME declared => declared
        | NONE => raise ERR name
            ("cvc5-1.3.4 RARE rule " ^ name ^
             " requires an explicit declared conclusion")
      val _ = Term.aconv (Thm.concl synthesized) declared orelse
        raise ERR name
          ("cvc5-1.3.4 RARE rule " ^ name ^
           " conclusion does not match its synthesized theorem")
    in
      discharge_rare_inventory_contract name prems synthesized
    end

  fun replay_rare_inventory admit name prems located_args from_printed opaque =
    case rare_inventory_lookup name of
      NONE => raise ERR "rare_inventory"
        ("internal cvc5-1.3.4 RARE inventory drift: " ^ name)
    | SOME entry =>
        let
          val args = List.map (fn (located : located_term) => #term located)
            located_args
          fun source_args recipe =
            normalize_rare_source_arguments name (#formals recipe)
              located_args
        in
          case #replay_kind entry of
            RareArgumentRewrite =>
              from_printed (fn conclusion =>
                validate_rare_inventory_contract name prems conclusion
                  (replay_rare_rewrite name args))
          | RareRecursiveArgumentRewrite =>
              opaque (discharge_rare_inventory_contract name prems
                (replay_rare_rewrite name args))
          | RareSourceRecipe recipe =>
              opaque (replay_rare_source_recipe admit (#family entry) name
                recipe prems (source_args recipe))
          | RareSourceUnsupported (_, reason) =>
              raise ERR name
                ("unsupported cvc5-1.3.4 RARE rule " ^ name ^ ": " ^ reason)
          | RareStringRecipe _ =>
              opaque (replay_inventory_string_rule admit name prems args)
          | RareContainsRefl =>
              opaque (discharge_rare_inventory_contract name prems
                (replay_str_contains_refl admit args))
          | RareContainsSplitChar =>
              opaque (replay_contains_split_char prems args)
          | RareUnsupported diagnostic => raise ERR name diagnostic
        end

  fun unsupported_step ({id, rule, ...} : step) =
    raise ERR "replay_step"
      ("unsupported CPC step: rule=" ^ #name rule ^ "; namespace=" ^
       namespace_name (#namespace rule) ^ "; step=" ^ id)

  fun replay_step_admitted datatype_admit record_scope
      strong_canon state (step : step) =
    SmtResource.replay_step (#name (#rule step)) (fn state =>
    (* Keep Seq admission failures opaque to every enclosing HOL_ERR rung.
       A graph invocation owns the outer scope when this worker is nested. *)
    SmtSeqProve.with_admission_errors (fn () =>
    let
      val {id, pop_scope, conclusion = printed, instance = _, rule, premises,
        args = located_args, args_error} = step
      val args = List.map (fn (located : located_term) => #term located)
        located_args
      val premise_steps = List.map
        (find_step "replay_step" state) premises
      val prems = List.map step_theorem premise_steps
      fun opaque theorem =
        let
          val term = Thm.concl theorem
          val reason = "CPC rule " ^ #name rule ^
            " omitted a result containing an exact conjunction"
        in
          exact_result
            (conjunction_free_semantic_provenance reason term) theorem
        end
      fun datatype_result prove =
        let
          val theorem = prove datatype_admit args
          val provenance =
            case located_args of
              [located] => #provenance located
            | _ => UnavailableProvenance
                "datatype rule lacks its exact result argument"
        in exact_result provenance theorem end
      (* Arithmetic relation rewrites construct both equality endpoints from
         their typed operands.  When the successful theorem contains no HOL
         conjunction at either endpoint, Atomic is exact: there is no erased
         conjunction boundary to recover or guess. *)
      fun conjunction_free_equality_result reason theorem =
        let val _ = boolSyntax.dest_eq (Thm.concl theorem) in
          exact_result
            (conjunction_free_semantic_provenance reason
              (Thm.concl theorem)) theorem
        end
        handle Feedback.HOL_ERR _ => unavailable_result reason theorem
      fun attempt work fallback =
        work () handle Feedback.HOL_ERR _ => fallback ()
      fun trans_phase name work =
        if cpc_trace_full () then
          profile ("CPC(trans:" ^ name ^ ")") work ()
        else work ()
      fun canonical_handler replay =
        let val exposed = List.map expose_true_equality prems in
          replay exposed
        handle Feedback.HOL_ERR _ =>
          (replay (List.map expose_true_equality (canonical_premises exposed))
           handle Feedback.HOL_ERR _ =>
             Conv.CONV_RULE strong_canon
               (replay (List.map expose_true_equality
                 (List.map (Conv.CONV_RULE strong_canon) exposed))))
        end
      fun checked_resolution () =
        let
          val name = #name rule
          val same = Library.same_term
          fun bad message = raise ERR name message
          fun annotated polarity pivot : SmtClause.pivot =
            if Term.type_of pivot <> Type.bool then
              bad "resolution pivot is not Boolean"
            else if same polarity boolSyntax.T then
              {positive = true, atom = pivot}
            else if same polarity boolSyntax.F then
              {positive = false, atom = pivot}
            else bad "resolution polarity is not Boolean"
          fun annotation (polarity : located_term) (pivot : located_term) =
            let
              val sign = annotated (#term polarity) (#term pivot)
              val negative = negate_occurrence pivot
              val pair =
                if #positive sign then (pivot, negative)
                else (negative, pivot)
            in (sign, pair) end
          fun annotations count args =
            if count < 1 orelse List.length args <> 2 * count then
              bad "wrong number of resolution annotations"
            else ListPair.mapEq (fn (p, t) => annotation p t)
              (List.take (args, count), List.drop (args, count))

          (* The CPC boundaries may differ even at identical HOL terms.
             Only compare visible operand shells. Pairs of shared children
             reuse the same comparison within this resolution step. *)
          val shape_memo = Susp.delay (fn () =>
            SmtSkeletonProve.new_sparse_buckets provenance_bucket_count)
          fun same_shape left right =
            if Portable.pointer_eq (left, right) then true
            else
              let
                fun children ls rs = ListPair.allEq
                  (fn (l, r) => same_shape l r) (ls, rs)
                fun compare () =
                  case (left, right) of
                    (ApplicationProvenance (l, ls),
                     ApplicationProvenance (r, rs)) =>
                       if l = r then children ls rs
                       else l <> "or" andalso r <> "or"
                  | (ConjunctionProvenance (RecoveredConjunction, _), _)
                  | (_, ConjunctionProvenance (RecoveredConjunction, _)) =>
                       true
                  | (ConjunctionProvenance (_, ls),
                     ConjunctionProvenance (_, rs)) => children ls rs
                  | (EqualityProvenance (l, r), EqualityProvenance (l', r')) =>
                       same_shape l l' andalso same_shape r r'
                  | (BinderProvenance (head, l),
                     BinderProvenance (other, r)) =>
                       head = other andalso same_shape l r
                  | (BinderBlockProvenance (head, n, l),
                     BinderBlockProvenance (other, m, r)) =>
                       head = other andalso n = m andalso same_shape l r
                  | (BinderProvenance (head, l),
                     BinderBlockProvenance (other, n, r))
                  | (BinderBlockProvenance (head, n, l),
                     BinderProvenance (other, r)) =>
                       head = other andalso n = 1 andalso same_shape l r
                  | _ => true
                val {peek, put} = Susp.force shape_memo
                val bucket = (33 * provenance_bucket left +
                  provenance_bucket right) mod provenance_bucket_count
                fun entries () = Option.getOpt (peek bucket, [])
              in case List.find (fn (l, r, _) =>
                    Portable.pointer_eq (left, l) andalso
                    Portable.pointer_eq (right, r)) (entries ()) of
                  SOME (_, _, result) => result
                | NONE =>
                    let val result = compare () in
                      put (bucket, (left, right, result) :: entries ());
                      result
                    end
              end
          (* The negation made by an annotation is a fresh term. It cannot
             add source boundaries, so query the memo with its operand.
             Keep the whole literal and its provenance for the comparison. *)
          fun occurrence_needs_provenance term =
            case satCommonTools.dest_negation term of
              SOME operand => needs_provenance operand
            | NONE => needs_provenance term
          (* Two unary negations preserve precisely the same source
             occurrences when their operands share the provenance. *)
          fun shared_source left right =
            Portable.pointer_eq (left, right) orelse
            (case (left, right) of
               (ApplicationProvenance ("not", [l]),
                ApplicationProvenance ("not", [r])) =>
                  Portable.pointer_eq (l, r)
             | _ => false)
          fun same_occurrence (left : located_term) (right : located_term) =
            same (#term left) (#term right) andalso
            (shared_source (#provenance left) (#provenance right) orelse
             not (occurrence_needs_provenance (#term left)) orelse
             same_shape (#provenance left) (#provenance right))

          (* A missing boundary may use the checked HOL spine locally. *)
          fun spine stop term =
            let
              fun walk tm =
                if stop tm then [tm]
                else case satCommonTools.dest_disjunction tm of
                    SOME (first, rest) => first :: walk rest
                  | NONE => [tm]
            in if same term boolSyntax.F then [] else walk term end
          fun semantic stop term =
            List.map (unavailable_occurrence "resolution operand boundary missing")
              (spine stop term)
          fun view stop whole step =
            let val source = step_located step in
              if same_occurrence whole source then [source]
              else case Susp.force (#occurrences step) of
                SOME operands => operands
              | NONE => semantic stop (#term source)
            end
          val finish = clause_occurrence_result name
          fun binary () =
            case (located_args, premise_steps) of
              ([polarity, term], [first, second]) =>
                let
                  val (pivot, (left, right)) = annotation polarity term
                  fun operand sought step =
                    view (same (#term sought)) sought step
                  fun remove pivot occurrences =
                    let
                      fun seek _ _ [] =
                            bad "annotated pivot is absent from its clause"
                        | seek index kept (literal :: rest) =
                            if same_occurrence pivot literal then
                              (index, List.revAppend (kept, rest))
                            else seek (index + 1) (literal :: kept) rest
                    in seek 0 [] occurrences end
                  val left_view = operand left first
                  val right_view = operand right second
                  val (left_index, left_tail) = remove left left_view
                  val (right_index, right_tail) = remove right right_view
                  val theorem = SmtClause.resolve_at pivot
                    (List.map #term left_view, step_theorem first, left_index)
                    (List.map #term right_view, step_theorem second, right_index)
                in finish theorem (left_tail @ right_tail) end
            | _ => bad "expected two premises, a polarity and a pivot"

          (* CPC collects the left pivots in reverse proof order. Each such
             pivot is erased once from each earlier clause. The right pivot
             is additionally erased from its own premise. *)
          fun chain_views first rest pivots pairs =
            let
              val (initial, _) = List.hd pairs
              val stops = List.foldl
                (fn ({atom, ...} : SmtClause.pivot, saved) =>
                  if boolSyntax.is_disj atom then
                    HOLset.add (saved, atom)
                  else saved) Term.empty_tmset pivots
              fun boundary tm = boolSyntax.is_disj tm andalso
                HOLset.member (stops, tm)
              val first_view = view boundary initial first
              val rest_views = ListPair.mapEq
                (fn (step, (_, right)) => view boundary right step)
                (rest, pairs)

              (* Pending pivot counts are shared by all earlier clauses.
                 A clause consumes a local copy of each count it meets. *)
              type count = {pending : int ref, remaining : int ref,
                            clause : int ref}
              val size = 2 * Int.min (2046, List.length pivots) + 1
              val slot = SmtReplayImport.pointer_bucket 4 size
              val table = Array.array (size, [] : (located_term * count) list)
              fun find literal bucket =
                Option.map #2 (List.find (fn (tm, _) => same_occurrence tm literal)
                  bucket)
              fun count literal =
                let
                  val index = slot (#term literal)
                  val bucket = Array.sub (table, index)
                in case find literal bucket of
                    SOME count => count
                  | NONE =>
                      let
                        val count = {pending = ref 0, remaining = ref 0,
                                     clause = ref 0}
                        val _ = Array.update
                          (table, index, (literal, count) :: bucket)
                      in count end
                end
              val ordinal = ref 0
              fun difference literals =
                let
                  val _ = ordinal := !ordinal + 1
                  val current = !ordinal
                  fun keep literal =
                    case find literal (Array.sub (table, slot (#term literal))) of
                      NONE => true
                    | SOME {pending, remaining, clause} =>
                        let
                          val _ = if !clause = current then ()
                            else (clause := current; remaining := !pending)
                        in
                          if !remaining = 0 then true
                          else (remaining := !remaining - 1; false)
                        end
                in List.filter keep literals end
              fun add_clause ((literals, (left, right)), suffix) =
                let
                  val remove = #pending (count right)
                  val _ = remove := !remove + 1
                  val kept = difference literals
                  val _ = remove := !remove - 1
                  val retain = #pending (count left)
                  val _ = retain := !retain + 1
                in kept @ suffix end
              val suffix = List.foldr add_clause []
                (ListPair.zipEq (rest_views, pairs))
            in (first_view :: rest_views, difference first_view @ suffix) end
          fun chain recorded annotations_args =
            case premise_steps of
              first :: rest =>
                let
                  val annotated = annotations (List.length rest) annotations_args
                  val (pivots, pairs) = ListPair.unzip annotated
                  val (views, expected) = chain_views first rest pivots pairs
                  val inputs = ListPair.mapEq
                    (fn (step, view) => (step_theorem step, #refutation step,
                      List.map #term view)) (premise_steps, views)
                  fun prove target literals =
                    profile "CPC(chain:refute)"
                      (fn () => refute_chain inputs pivots target literals) ()
                in case recorded of
                    NONE =>
                      let val terms = List.map #term expected in
                        finish (prove (SmtClause.term terms) terms) expected
                      end
                  | SOME target =>
                      let
                        val target_term = #term target
                        val target_view = case source_clause_literals target of
                            SOME terms => resolution_occurrences target terms
                          | NONE => semantic (Lib.K false) target_term
                        val size = 2 * Int.min (2046, List.length target_view) + 1
                        val slot = SmtReplayImport.pointer_bucket 4 size
                        val index =
                          Array.array (size, [] : located_term list)
                        fun remember item =
                          let val i = slot (#term item) in
                            Array.update (index, i, item :: Array.sub (index,i))
                          end
                        fun member item =
                          List.exists (same_occurrence item)
                            (Array.sub (index, slot (#term item)))
                        val _ = List.app remember target_view
                        val proof_view =
                          if List.all member expected then
                            List.map #term target_view
                          else
                            (* Setification can turn the clause back into a
                               single disjunction-valued formula. *)
                            case expected of
                              first :: rest =>
                                if same_occurrence first target andalso
                                   List.all (same_occurrence first) rest
                                then [target_term]
                                else bad
                                  "recorded clause omits a surviving literal"
                            | [] => List.map #term target_view
                      in located_result name
                        (prove target_term proof_view) target
                      end
                end
            | [] => bad "expected a resolution premise"
        in
          case name of
            "resolution" => binary ()
          | "chain_resolution" => chain NONE located_args
          | "chain_m_resolution" => (case located_args of
                target :: rest => chain (SOME target) rest
              | _ => bad "macro resolution lacks its target clause")
          | _ => bad "unknown resolution rule"
        end
      fun canonical_reordering () =
        let
          val target = expect_one_arg "reordering" args
          fun contains_real_div term =
            Library.contains_const SmtReplayCanon.smt_rdiv_tm term orelse
            not (List.null
              (HolKernel.find_terms realSyntax.is_div term))
          val uses_real_div =
            List.exists contains_real_div
              (target :: List.map Thm.concl prems)
          fun real_div_reordering () =
            if uses_real_div then
              profile "CPC(rung:reordering/real_div)"
                (fn () => replay_normalized_reordering
                  (real_div_reordering_conv strong_canon) prems target) ()
            else
              raise ERR "reordering"
                "real-division normalization is inapplicable"
        in
          replay_normalized_reordering SmtReplayCanon.cpc_canon_conv
            prems target
          handle Feedback.HOL_ERR _ =>
            real_div_reordering ()
          handle Feedback.HOL_ERR _ =>
            replay_normalized_reordering strong_canon prems target
        end
      val handler = #replay_handler rule
      val (state_after, popped_hyp) =
        if pop_scope then
          let val (hyp, outer) = pop_scope_hyp state
          in (outer, SOME hyp) end
        else (state, NONE)
      exception TargetError of Feedback.hol_error
      fun read_target read input =
        read input handle Feedback.HOL_ERR error => raise TargetError error
      fun from_printed prove =
        case read_target (Option.map Susp.force) printed of
          NONE => opaque (prove NONE)
        | SOME located =>
            located_result (#name rule) (prove (SOME (#term located))) located
      fun audit result =
        (Option.app (fn hyp =>
           check_scope_hypotheses (#term hyp) state_after
             (result_theorem result))
           popped_hyp;
         result)
      fun general_step located =
        let
          val premises = case popped_hyp of
              SOME hyp => List.map (discharge_scope (#term hyp)) prems
            | NONE => prems
        in
          audit (located_result "general CPC step"
            (profile "CPC(step:general)" (SmtStepProve.prove premises)
              (#term located)) located)
        end
      fun target () = read_target stated_conclusion step
      fun prove_stated () =
        case target () of
          SOME located => general_step located
        | NONE => unsupported_step step
      fun recover fast_error =
        let
          val fallback = case target () of
              SOME located => SOME located
            | NONE =>
                (case (handler, located_args) of
                   (HAciNorm, [located]) => SOME located
                 | _ => NONE)
        in
          case fallback of
            NONE => raise Feedback.HOL_ERR fast_error
          | SOME located =>
              (general_step located
               handle Feedback.HOL_ERR general_error =>
                 raise ERR "replay_step" (Feedback.message_of fast_error ^
                   "; general step prover: " ^
                   Feedback.message_of general_error))
        end
      fun fast () =
        case handler of
           HRefl =>
               let
                 val theorem = replay_refl args
                 val provenance =
                   case located_args of
                     [located] => EqualityProvenance
                       (#provenance located, #provenance located)
                   | _ => UnavailableProvenance
                       "refl lacks one exact operand occurrence"
               in exact_result provenance theorem end
           | HEqRefl =>
               let
                 val theorem = replay_eq_refl args
                 val provenance =
                   case located_args of
                     [located] => EqualityProvenance
                       (EqualityProvenance
                          (#provenance located, #provenance located),
                        AtomicProvenance)
                   | _ => UnavailableProvenance
                       "eq_refl lacks one exact operand occurrence"
               in exact_result provenance theorem end
           | HSymm => replay_symm_result premise_steps
           | HTrans =>
               if List.exists (is_reglan_equiv o Thm.concl) prems then
                 unavailable_result
                   "RegLan transitivity uses semantic language equivalence"
                   (replay_trans prems)
               else trans_phase "shared" (fn () =>
                 replay_shared_trans_result premise_steps)
           | HCong =>
               if List.exists (is_reglan_equiv o Thm.concl) prems then
                 (case args of
                    [source] => unavailable_result
                      "RegLan congruence uses semantic language equivalence"
                      (if is_reglan_equiv source then
                         replay_reglan_cong_from_source source prems
                       else if Type.compare
                         (Term.type_of source, reglan_ty) = EQUAL then
                         replay_reglan_producer_cong_from_source source prems
                       else replay_reglan_consumer_cong_from_source source prems)
                  | _ => from_printed
                      (fn SOME target => replay_reglan_cong target prems
                        | NONE => raise ERR "cong" "expected one CPC argument"))
               else
                 (case located_args of
                    [source] => replay_positional_cong source premise_steps
                  | _ => raise ERR "cong" "expected exactly one CPC :args term")
           | HHoCong => opaque ( replay_ho_cong prems)
           | HBetaReduce => opaque ( replay_beta_reduce args)
           | HLambdaElim => opaque ( replay_lambda_elim args)
           | HEqResolve =>
               let
                 val (theorem, provenance) =
                   replay_eq_resolve_with_provenance premise_steps
               in exact_result provenance theorem end
           | HContra => opaque (canonical_handler replay_contra)
           | HFalseIntro => opaque ( replay_false_intro prems)
           | HFalseElim => opaque ( replay_false_elim prems)
           | HTrueElim => replay_true_elim_result premise_steps
           | HTrueIntro => opaque ( replay_true_intro prems)
           | HEvaluate =>
               conjunction_free_equality_result
                 "evaluation result contains an exact conjunction"
                 (replay_evaluate args)
           | HAndElim =>
               (case premise_steps of
                  [premise_step] =>
                    let
                      val (theorem, provenance) =
                        replay_and_elim args premise_step
                    in exact_result provenance theorem end
                | _ => raise ERR "and_elim"
                    "expected exactly one CPC premise")
           | HInstantiate =>
               replay_instantiate_result opaque located_args premise_steps
           | HNotImpliesElim2 => replay_not_implies_elim2 premise_steps
           | HNotImpliesElim1 => replay_not_implies_elim1 premise_steps
           | HImpliesElim => replay_implies_elim premise_steps
           | HFactoring => replay_factoring premise_steps
           | HReordering =>
               let
                 val direct = case (premise_steps, located_args) of
                     ([premise], [target]) =>
                       (case (#clause (#result premise),
                              source_clause_literals target) of
                          (SOME clause, SOME literals) =>
                            SmtClause.align literals clause
                        | _ => NONE)
                   | _ => NONE
               in case direct of
                   SOME clause => located_result "reordering"
                     (SmtClause.theorem clause) (List.hd located_args)
                 | NONE =>
                     let
                       val theorem = SmtResource.or_else
                         (fn () => replay_reordering prems args)
                         canonical_reordering
                     in case located_args of
                         [target] =>
                           if Term.aconv (Thm.concl theorem) (#term target) then
                             located_result
                               "checked reordering recorded target"
                               theorem target
                           else raw_unavailable_result
                             "reordering endpoint differs from recorded target"
                             theorem
                       | _ => raw_unavailable_result
                           "reordering lacks one recorded target" theorem end
               end
           | HExistsElim => opaque ( replay_rare_rewrite "exists-elim" args)
           | HSplit =>
               (case (prems, args) of
                  ([], [p]) =>
                    if Term.type_of p = Type.bool then
                      exact_result (ApplicationProvenance ("or",
                        [#provenance (List.hd located_args),
                         ApplicationProvenance ("not",
                           [#provenance (List.hd located_args)])]))
                        (Thm.SPEC p boolTheory.EXCLUDED_MIDDLE)
                    else raise ERR "replay_split"
                      "split expects no premises and one Boolean argument"
                | _ => raise ERR "replay_split"
                    "split expects no premises and one Boolean argument")
           | HCnf =>
               let val (theorem, literals) =
                 replay_cnf_with_literals (#name rule) located_args
               in clause_occurrence_result (#name rule) theorem literals end
           | HNotEquivElim1 => replay_not_equiv_elim1 premise_steps
           | HNotEquivElim2 => replay_not_equiv_elim2 premise_steps
           | HEquivElim2 => replay_equiv_elim2 premise_steps
           | HEquivElim1 => replay_equiv_elim1 premise_steps
           | HArithRule =>
               replay_arith_rule_result (#name rule) located_args
           | HArithRel => opaque (replay_arith_rel prems args)
           | HArithAbsEq => opaque ( replay_arith_abs_eq args)
           | HArithAbsIntGt => opaque ( replay_arith_abs_int_gt args)
           | HArraysSelectConst => opaque ( replay_arrays_select_const args)
           | HArraysReadOverWrite => opaque (
               replay_arrays_read_over_write (#name rule) prems args)
           | HIteNegBranch => replay_ite_neg_branch located_args prems
           | HIteRewrite =>
               replay_ite_rewrite (#name rule) prems located_args
           | HTrust =>
               let
                 val prove = replay_trust_admitted datatype_admit
                   state prems
               in
                 case target () of
                   SOME located =>
                     located_result (#name rule) (prove (#term located))
                       located
                 | NONE => opaque (prove (expect_one_arg "trust" args))
               end
           | HIteEq => opaque ( replay_ite_eq args)
           | HIteElim1 => replay_ite_elim1 premise_steps
           | HIteElim2 => replay_ite_elim2 premise_steps
           | HNotIteElim1 => replay_not_ite_elim1 premise_steps
           | HNotIteElim2 => replay_not_ite_elim2 premise_steps
           | HQuantUnusedVars => opaque ( replay_quant_unused_vars args)
           | HQuantDtSplit =>
               let
                 val theorem = replay_quant_dt_split args
               in
                 case located_args of
                   [located] => located_result
                     "quantified datatype split exact argument" theorem located
                 | _ => unavailable_result
                     "quantified datatype split lacks one equality argument"
                     theorem
               end
           | HQuantRewrite =>
               let
                 val theorem = replay_quant_rewrite (#name rule) located_args
               in
                 case located_args of
                   [located] => located_result
                     "quantifier rewrite exact argument" theorem located
                 | _ => unavailable_result
                     "quantifier rewrite lacks one exact equality argument"
                     theorem
               end
           | HAlphaEquiv => opaque ( replay_alpha_equiv args)
           | HProcessScope =>
               let
                 val {theorem, provenance} = replay_process_scope_with_boundary
                   strong_canon located_args premise_steps
                 val result = exact_result provenance theorem
                 (* Keep the genuine producer result for the boundary
                    consumer before cache_step compacts its metadata. *)
                 val () =
                   Option.app (fn held => held := SOME result) record_scope
               in result end
           | HNotAnd => opaque (replay_not_and premise_steps)
           | HNotOrElim =>
               let
                 val (theorem, provenance) =
                   replay_not_or_elim args premise_steps
               in exact_result provenance theorem end
           | HNotNotElim =>
               let
                 val theorem = replay_not_not_elim prems
                 val provenance =
                   case premise_steps of
                     [premise] =>
                       (case step_provenance premise of
                          ApplicationProvenance
                            ("not", [ApplicationProvenance
                              ("not", [inner])]) => inner
                        | UnavailableProvenance reason =>
                            UnavailableProvenance
                              ("not_not_elim operand unavailable: " ^ reason)
                        | AmbiguousProvenance reason =>
                            AmbiguousProvenance
                              ("not_not_elim operand ambiguous: " ^ reason)
                        | _ => UnavailableProvenance
                            "not_not_elim premise lacks exact double-negation syntax")
                   | _ => UnavailableProvenance
                       "not_not_elim has wrong premise count"
               in exact_result provenance theorem end
           | HAndIntro =>
               let
                 val (theorem, provenance) =
                   replay_and_intro premise_steps
               in exact_result provenance theorem end
           | HSkolemize =>
               replay_skolemize target premise_steps
           | HArithMultNeg => opaque ( replay_arith_mult_neg args)
           | HArithMultPos => opaque ( replay_arith_mult_pos args)
           | HArithMultSign => opaque ( replay_arith_mult_sign args)
           | HArithTrichotomy =>
               opaque (replay_arith_trichotomy prems)
           | HArithReduction =>
               let
                 val (theorem, provenance) =
                   replay_arith_reduction target located_args
               in exact_result provenance theorem end
           | HArithMaxGeq1 => opaque ( replay_arith_max_geq1 args)
           | HArithMaxGeq2 => opaque ( replay_arith_max_geq2 args)
           | HArithMinLt2 => opaque ( replay_arith_min_lt2 args)
           | HIntTightLb => opaque ( replay_int_tight_lb prems)
           | HIntTightUb => opaque ( replay_int_tight_ub prems)
           | HModusPonens =>
               let val theorem = replay_modus_ponens prems in
                 case premise_steps of
                   [_, implication] =>
                     let
                       val (_, consequent) = binary_occurrences "modus_ponens"
                         boolSyntax.dest_imp (step_located implication)
                     in
                       case #provenance consequent of
                         UnavailableProvenance _ => opaque theorem
                       | provenance => exact_result provenance theorem
                     end
                 | _ => opaque theorem
               end
           | HArithSumUb => opaque ( replay_arith_sum_ub prems)
           | HArithMultAbsComparison => opaque (
               replay_arith_mult_abs_comparison prems)
           | HAciNorm =>
               (case located_args of
                  [target] =>
                    let
                      val theorem =
                        replay_aci_norm_admitted datatype_admit args
                      val theorem =
                        if is_reglan_equiv (#term target) then theorem
                        else
                          let
                            val (target_left, target_right) =
                              boolSyntax.dest_eq (#term target)
                            val theorem =
                              if Portable.pointer_eq
                                   (boolSyntax.lhs (Thm.concl theorem),
                                    target_left) then theorem
                              else Thm.TRANS (Thm.REFL target_left) theorem
                          in
                            if Portable.pointer_eq
                                 (boolSyntax.rhs (Thm.concl theorem),
                                  target_right) then theorem
                            else Thm.TRANS theorem (Thm.REFL target_right)
                          end
                    in
                      located_result "aci_norm result" theorem target
                    end
                | _ => unavailable_result
                    "aci_norm lacks one exact target occurrence"
                    (replay_aci_norm_admitted datatype_admit args))
           | HBvWordRewrite => opaque
               (replay_bv_word_rewrite (#name rule) args)
           | HBvXorDuplicate => opaque ( replay_bv_xor_duplicate args)
           | HBvNotIdemp => opaque ( replay_bv_not_idemp args)
           | HBvZeroExtendEliminate0 =>
               opaque (replay_bv_zero_extend_eliminate_0 args)
           | HBvShlByConst0 => opaque ( replay_bv_shl_by_const_0 args)
           | HBvShlByConst2 => opaque ( replay_bv_shl_by_const_2 args)
           | HBvLshrByConst0 => opaque ( replay_bv_lshr_by_const_0 args)
           | HBvAshrByConst0 => opaque ( replay_bv_ashr_by_const_0 args)
           | HBvBitwiseSlicing =>
               let val theorem = replay_bv_bitwise_slicing args in
                 case located_args of
                   [target] => located_result
                     "bitwise slicing exact target" theorem target
                 | _ => opaque theorem
               end
           | HBvPolyNorm =>
               let val theorem =
                 if #name rule = "bv_bitblast_step" then
                   replay_bv_bitblast_step args
                 else replay_bv_poly_norm args
               in
                 case located_args of
                   [target] => located_result
                     "bv_poly_norm exact target" theorem target
                 | _ => opaque theorem
               end
           | HSeqRewrite => opaque (
               replay_seq_rewrite datatype_admit (#name rule) prems args)
           | HRareInventory =>
               replay_rare_inventory datatype_admit (#name rule)
                 prems located_args from_printed opaque
           | HArraysExt =>
               if List.null args then
                 opaque (replay_ext "arrays_ext" prems)
               else raise ERR "arrays_ext" "expected no arguments"
           | HSetsExt => opaque (replay_ext "sets_ext" prems)
           | HSetsRewrite => opaque (
               replay_sets state (#name rule) prems args)
           | HRewrite =>
               let
                 val theorem = replay_rare_rewrite (#name rule) args
               in
                 exact_result
                   (rare_rewrite_provenance (#name rule) located_args
                      theorem) theorem
               end
           | HDatatype => opaque ( replay_datatype datatype_admit args)
           | HDtSplit => opaque
               (replay_dt_split_with_admission datatype_admit args)
           | HDtCycle => datatype_result replay_dt_cycle
           | HDatatypeEq => datatype_result replay_datatype_eq
           | HResolution => checked_resolution ()
           | HString => opaque (
               replay_string datatype_admit state (#name rule) prems args)
           | HCoreLaw law =>
               let
                 val located_target = ref NONE
                 val positional_result = ref NONE
                 fun congruence () =
                   case located_args of
                     [source] =>
                       let val result =
                         replay_positional_cong source premise_steps
                       in
                         positional_result := SOME result;
                         result_theorem result
                       end
                   | _ => raise ERR "cong" "expected one application argument"
                 fun stated () =
                   let val located = target () in
                     located_target := located;
                     Option.map (fn (tm : located_term) => #term tm) located
                   end
                 val theorem = CPC_CoreLaw.prove_lazy law
                   {premises = prems, args = args, stated = stated,
                    congruence = congruence,
                    distinct_value = prove_distinct_value datatype_admit}
               in
                 case (!positional_result, !located_target) of
                   (SOME result, _) => result
                 | (_, SOME located) =>
                     located_result (#name rule) theorem located
                 | _ =>
                     (case located_args of
                        [located] =>
                          if Library.same_term (#term located)
                              (Thm.concl theorem)
                          then located_result (#name rule) theorem located
                          else opaque theorem
                      | _ => opaque theorem)
               end
           | HStepProve => prove_stated ()
           | HScope => unsupported_step step
      fun direct () =
        profile ("CPC(handler:" ^ namespace_name (#namespace rule) ^
          "/" ^ #name rule ^ ")") (fn () =>
          case popped_hyp of
            SOME hyp =>
              if handler = HScope then
                let
                  val premise = expect_one_premise "scope" premise_steps
                  val theorem =
                    discharge_scope (#term hyp) (step_theorem premise)
                  val provenance = ApplicationProvenance
                    ("=>", [#provenance hyp, step_provenance premise])
                in audit (exact_result provenance theorem) end
              else prove_stated ()
          | NONE => fast ()) ()
      fun dispatch () =
        case handler of
          HCoreLaw _ => direct ()
        | HStepProve => direct ()
        | HTrust => direct ()
        | _ =>
            if pop_scope andalso handler <> HScope then direct ()
            else (direct () handle Feedback.HOL_ERR err =>
              if handler = HArithRule andalso #name rule = "arith_poly_norm"
                 andalso SmtResource.is_limit err
              then raise Feedback.HOL_ERR err
              else recover err)
      fun report holerr =
        raise ERR "replay_step"
          ("CPC step " ^ id ^ " (rule " ^ #name rule ^
           ") failed: " ^ Feedback.message_of holerr ^
           (case args_error of
              NONE => ""
            | SOME reason => "; " ^ reason))
      val (result, theorem) =
        (let
           val result = dispatch ()
           val theorem = result_theorem result
           fun check_factoring (located : located_term) =
             if Term.aconv (Thm.concl theorem) (#term located) then ()
             else raise ERR "factoring" "printed conclusion mismatch"
           val _ = if handler = HFactoring then
               Option.app check_factoring
                 (read_target (Option.map Susp.force) printed)
             else ()
         in (result, theorem) end)
        handle Conv.UNCHANGED =>
          raise ERR "replay_step"
            ("CPC step " ^ id ^ " (rule " ^ #name rule ^
             ") failed: proof-producing conversion reported unchanged")
        | TargetError holerr => report holerr
        | Feedback.HOL_ERR holerr => report holerr
      val state = cache_step state_after id (#name rule) result
    in
      (if theorem_cache_enabled state then cache_thm state theorem else state,
       theorem)
    end)) state

  fun replay_step_with_scope_boundary record_scope strong_canon state step =
    replay_step_admitted (SmtDatatypeProve.default_admission ())
      record_scope strong_canon state step

  fun replay_step strong_canon state step =
    replay_step_with_scope_boundary NONE strong_canon state step

  fun replay_commands initial commands =
    let
      fun profile_bound name =
        case OS.Process.getEnv name of
          NONE => NONE
        | SOME text =>
            (case Int.fromString text of
               SOME n => if n > 0 then SOME n else
                 raise ERR "replay_commands" (name ^ " must be positive")
             | NONE => raise ERR "replay_commands"
                 (name ^ " must be a positive step number"))
      val profile_from = profile_bound "HOL4_CPC_PROFILE_FROM"
      val profile_to = profile_bound "HOL4_CPC_PROFILE_TO"
      val profile_step_count = ref 0
      val trace_level = cpc_trace_level ()
      val trace_steps = trace_level <> TraceOff
      val traced_steps = ref 0
      val replay_cpu_timer = if trace_steps then
        SOME (Timer.startCPUTimer ()) else NONE
      fun trace_profile () =
        let
          val results = Profile.results ()
          fun report name =
            case List.find (fn (candidate, _) => candidate = name) results of
              NONE => name ^ "=0"
            | SOME (_, info) =>
                name ^ "=" ^ Int.toString (#n info) ^ "/" ^
                Time.toString (#usr info)
          val names =
            ["CPC(handler:ProofRule/chain_m_resolution)",
             "CPC(handler:ProofRule/reordering)",
             "CPC(handler:ProofRule/eq_resolve)",
             "CPC(handler:ProofRule/cnf_or_neg)",
             "CPC(chain:refute)",
             "CPC(trans:shared/compare)",
             "CPC(trans:shared/nodewise)",
             "CPC(xor_tautology:simp)_OK",
             "CPC(xor_tautology:taut)_OK"]
          val ranked = Listsort.sort
            (fn ((_, left), (_, right)) =>
              Time.compare (#usr right, #usr left)) results
          val leaders = List.take (ranked, Int.min (5, List.length ranked))
          fun leader (name, info) =
            name ^ "=" ^ Time.toString (#usr info)
        in
          Feedback.HOL_MESG
            ("CPC replay profile: " ^
             String.concatWith " " (List.map report names));
          Feedback.HOL_MESG
            ("CPC replay leaders: " ^
             String.concatWith " " (List.map leader leaders));
          TextIO.flushOut TextIO.stdOut
        end
      fun trace_step (current : state) (step : CPC_Proof.step) =
        if trace_steps then
          let
            val count = !traced_steps + 1
            val _ = traced_steps := count
          in
            if count mod 25 = 0 orelse trace_level = TraceFull then
              let
                val {nongc, gc} = Timer.checkCPUTimes
                  (Option.valOf replay_cpu_timer)
                val gc_time = Time.+ (#usr gc, #sys gc)
              in
                Feedback.HOL_MESG
                  ("CPC replay progress: step=" ^ #id step ^
                   " rule=" ^ #name (#rule step) ^
                   " count=" ^ Int.toString count ^
                   " live=" ^ Int.toString
                     (Redblackmap.numItems (#steps current)) ^
                   " cpu=" ^ Time.toString (#usr nongc) ^
                   " gc=" ^ Time.toString gc_time);
                TextIO.flushOut TextIO.stdOut
              end
            else ();
            if count mod 1000 = 0 then trace_profile () else ()
          end
        else ()
      val commands =
        case OS.Process.getEnv "HOL4_CPC_REPLAY_STEP" of
          NONE =>
            (case OS.Process.getEnv "HOL4_CPC_REPLAY_STOP" of
               NONE => commands
             | SOME wanted =>
                 let
                   fun through acc pending =
                     case pending of
                       [] => raise ERR "replay_commands"
                         ("diagnostic stop step not found: " ^ wanted)
                     | command :: rest =>
                         let val accumulated = command :: acc in
                           case command of
                             STEP step =>
                               if #id step = wanted then
                                 List.rev accumulated
                               else through accumulated rest
                           | _ => through accumulated rest
                         end
                 in through [] commands end)
        | SOME wanted =>
            (case List.find
                (fn STEP step => #id step = wanted | _ => false) commands of
               SOME command => [command]
             | NONE => raise ERR "replay_commands"
                 ("diagnostic step not found: " ^ wanted))
      val command_count = List.length commands
      val _ = if trace_steps then
        (Feedback.HOL_MESG
           ("CPC replay setup: commands=" ^ Int.toString command_count);
         TextIO.flushOut TextIO.stdOut)
        else ()
      (* The liveness pass updates each counter in place. Short buckets
         stay cheap on ordinary IDs; longer ones use exact tree lookup. *)
      datatype use_count_bucket =
          Entries of (string * int ref) list
        | Tree of (string,int ref) Redblackmap.dict
      (* A prime cap reduces collisions among sequential solver IDs. *)
      val max_buckets = 262147
      val bucket_count = 2 * Int.min (command_count,max_buckets div 2) + 1
      val use_counts = Array.array (bucket_count,Entries [])
      fun use_count_bucket id =
        let
          val length = String.size id
          val limit = Int.min (length,64)
          fun loop index hash =
            if index = limit then hash
            else loop (index + 1) (Word.+
              (Word.* (hash,0w33),
               Word.fromInt (Char.ord (String.sub (id,index)))))
        in Word.toInt (Word.mod (loop 0 0w5381,Word.fromInt bucket_count)) end
      fun find_count id (Entries entries) =
            Option.map #2 (List.find (fn (saved,_) => saved = id) entries)
        | find_count id (Tree entries) = Redblackmap.peek (entries,id)
      fun use_count_ref id =
        let
          val index = use_count_bucket id
          val bucket = Array.sub (use_counts,index)
        in
          case find_count id bucket of SOME count => count
          | NONE =>
              let
                val count = ref 0
                val updated = case bucket of
                    Entries entries =>
                      let val all = (id,count) :: entries
                      in if List.length entries < 8 then Entries all
                         else Tree (Redblackmap.fromList String.compare all)
                      end
                  | Tree entries => Tree (Redblackmap.insert
                      (entries,id,count))
              in Array.update (use_counts,index,updated); count end
        end
      fun add_use id =
        let val count = use_count_ref id in count := !count + 1 end
      val _ = List.app
        (fn command =>
          case command of
            STEP {premises, ...} => List.app add_use premises
          | _ => ()) commands
      val _ = if trace_steps then
        (Feedback.HOL_MESG "CPC replay setup: liveness complete";
         TextIO.flushOut TextIO.stdOut)
        else ()
      fun use_count id =
        case find_count id (Array.sub (use_counts,use_count_bucket id)) of
          SOME count => !count
        | NONE => 0
      fun keep id = use_count id > 0
      fun discard_unreferenced state id =
        if keep id then state else remove_step state id
      fun consume state id =
        let
          val count = use_count_ref id
          val _ = !count > 0 orelse raise ERR "replay_commands"
            ("missing or exhausted premise-use count for step '" ^ id ^ "'")
          val remaining = !count - 1
          val _ = count := remaining
        in
          if remaining = 0 then remove_step state id else state
        end
      fun finish state id premises =
        discard_unreferenced
          (List.foldl
            (fn (premise, current) => consume current premise)
            state premises) id
      val strong_canon = strong_cpc_canon_conv
        (#translation_definitions initial)
      fun measured_step state step =
        case profile_from of
          NONE => replay_step strong_canon state step
        | SOME first =>
            let
              val _ = profile_step_count := !profile_step_count + 1
              val count = !profile_step_count
              val selected = count >= first andalso
                (case profile_to of NONE => true | SOME last => count <= last)
              fun work () = resolution_profile "step"
                (replay_step strong_canon state) step
            in
              if selected then
                HOLFlags.with_bflags
                  [(resolution_profile_flag, true),
                   (minisatResolve.sat_profile_flag, true)] work ()
              else replay_step strong_canon state step
            end
      val _ = if trace_steps then
        (Feedback.HOL_MESG "CPC replay setup: canonicalizer ready";
         TextIO.flushOut TextIO.stdOut)
        else ()
      fun loop state commands =
        case commands of
          [] => raise ERR "replay_commands" "empty CPC proof"
        | [ASSUME (id, {term, provenance})] =>
            let
              val thm = Thm.ASSUME term
              val state = cache_step (assert_hyp state term) id "assume"
                (exact_result provenance thm)
            in (state, thm) end
        | ASSUME (id, {term, provenance}) :: rest =>
            let
              val thm = Thm.ASSUME term
              val state = cache_step (assert_hyp state term) id "assume"
                (exact_result provenance thm)
              val state = discard_unreferenced state id
            in loop state rest end
        | [ASSUME_PUSH (id, located as {term, provenance})] =>
            let
              val thm = Thm.ASSUME term
              val state = cache_step (push_scope_hyp state located) id
                "assume-push" (exact_result provenance thm)
            in (state, thm) end
        | ASSUME_PUSH (id, located as {term, provenance}) :: rest =>
            let
              val thm = Thm.ASSUME term
              val state = cache_step (push_scope_hyp state located) id
                "assume-push" (exact_result provenance thm)
              val state = discard_unreferenced state id
            in loop state rest end
        | [STEP step] =>
            let
              val _ = trace_step state step
              val result = measured_step state step
              val _ = if trace_steps then
                (Feedback.HOL_MESG
                   ("CPC replay progress: completed=" ^ #id step);
                 trace_profile ();
                 TextIO.flushOut TextIO.stdOut)
              else ()
            in result end
        | STEP step :: rest =>
            let
              val _ = trace_step state step
              val (state, _) = measured_step state step
              val state = finish state (#id step) (#premises step)
            in loop state rest end
    in loop initial commands end

  fun index_hypotheses reuse_context context prove =
    let
      fun transport hyp_conv assumption =
        case SmtReplayCanon.transport_hypothesis hyp_conv assumption of
          SOME theorem => theorem
        | NONE => raise ERR "remove_extra_hyps"
            "normalized assumption did not match extra hypothesis"
    in
        if not reuse_context then
          fn hyp_conv => Lib.tryfind (transport hyp_conv o prove) context
        else let
          val sources = Susp.delay (fn () =>
            List.map (fn assumption => Susp.delay (fn () => prove assumption))
              context)
          val pending = ref NONE
          val indexed = ref (Redblackmap.mkDict Term.compare)
          fun keep_first (previous, _) = previous
        in
          fn hyp_conv =>
            let
              val key = boolSyntax.rhs (Thm.concl hyp_conv)
              fun search remaining = Lib.tryfind
                (transport hyp_conv o Susp.force) remaining
              fun use (assumption, rest) =
                case Lib.total (transport hyp_conv) assumption of
                  SOME theorem => theorem
                | NONE => search rest
              fun extend [] = search []
                | extend (source :: rest) =
                  (* Failed suspensions can be retried by the next lookup.
                     Keep the cursor here and search the remaining sources
                     in context order for this lookup. *)
                  case Lib.total Susp.force source of
                    NONE => search rest
                  | SOME assumption =>
                      let
                        val conclusion = Thm.concl assumption
                        val entry = (assumption, rest)
                        val () = indexed := Redblackmap.insertWith keep_first
                          (!indexed, conclusion, entry)
                        val () = pending := SOME rest
                      in
                        if Term.aconv conclusion key then use entry
                        else extend rest
                      end
            in
              case Redblackmap.peek (!indexed, key) of
                SOME entry => use entry
              | NONE => extend (case !pending of
                    SOME remaining => remaining
                  | NONE => Susp.force sources)
            end
        end
    end

  (* Recognize the definition spine before opening any native binders.
     The count-only bodies are used solely for testing the syntax. *)
  fun instantiate_isolated_definition free_vars context_vars (hyp, result) =
    let
      val operation = "instantiate_isolated_definition"
      fun decline () = raise ERR operation "no isolated definition"
      fun forall_body term =
        if Term.is_comb term andalso
           Term.same_const boolSyntax.universal (Term.rator term) andalso
           Term.is_abs (Term.rand term) then SOME (Term.rand term)
        else NONE
      fun candidate arity term =
        case forall_body term of
          SOME binder => candidate (arity + 1)
            (SmtReplayTermBridge.count_body binder)
        | NONE =>
            case Lib.total boolSyntax.dest_eq term of
              SOME (left, _) =>
                let val (head, args) = boolSyntax.strip_comb left in
                  if Term.is_var head andalso List.length args = arity andalso
                     List.all Term.is_var args then head
                  else decline ()
                end
            | NONE => decline ()
      val variable = candidate 0 hyp
      fun has_variable vars = HOLset.member (vars, variable)
      val others = HOLset.delete (Thm.hypset result, hyp)
      val _ = if has_variable (Susp.force context_vars) orelse
        Option.isSome (HOLset.find (has_variable o free_vars) others)
        then decline () else ()
      (* Kernel INST visits the whole sequent even when its substitution
         changes only the definition. Charge the unfolded occurrences. *)
      val maximum = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      fun admit (term, remaining) =
        if SOME maximum = Int.maxInt then remaining
        else
          let val size = SmtResource.term_nodes_up_to remaining term in
            if size > remaining then SmtResource.node_limit operation maximum
            else remaining - size
          end
      val remaining = admit (hyp, maximum)
      val original_vars = free_vars hyp
      fun open_parameters parameters theorem =
        case forall_body (Thm.concl theorem) of
          NONE => (List.rev parameters, Thm.concl theorem)
        | SOME binder =>
            let
              val (domain, _) = Type.dom_rng (Term.type_of binder)
              fun fresh_variable () =
                let val fresh = Term.genvar domain in
                  if HOLset.member (original_vars, fresh)
                  then fresh_variable () else fresh
                end
              val fresh = fresh_variable ()
            in
              open_parameters (fresh :: parameters) (Thm.SPEC fresh theorem)
            end
      val (parameters, equation) = open_parameters [] (Thm.ASSUME hyp)
      val (left, right) = boolSyntax.dest_eq equation
      val (head, arguments) = boolSyntax.strip_comb left
      val _ = if Term.aconv variable head andalso
        ListPair.allEq (fn (x, y) => Term.aconv x y) (parameters, arguments)
        andalso not (has_variable (free_vars right)) then () else decline ()
      val _ = HOLset.foldl admit
        (admit (Thm.concl result, remaining)) others
      val value = boolSyntax.list_mk_abs (parameters, right)
      fun apply (parameter, theorem) =
        let val equation = Thm.AP_THM theorem parameter in
          Thm.TRANS equation
            (Thm.BETA_CONV (boolSyntax.rhs (Thm.concl equation)))
        end
      val instance = List.foldl apply (Thm.REFL value) parameters
      val definition = Thm.GENL parameters instance
    in
      Drule.PROVE_HYP definition
        (Thm.INST [{redex = variable, residue = value}] result)
    end

  (* Match a deferred array bag echo to a source hypothesis with the same
     pointwise count meaning. Cache the checked result for closure. *)
  fun array_bag_echoes reuse context =
    let
      val conv = SmtBagProve.count_echo_conv
      val lookup = index_hypotheses reuse context
        (Conv.CONV_RULE conv o Thm.ASSUME)
      val cache = SmtReplayCanon.new_pointer_table ()
      fun prove hyp =
        let val equation = conv hyp in
          Drule.EQT_ELIM equation handle Feedback.HOL_ERR _ => lookup equation
        end
      fun checked hyp = Exn.Res
        (profile "CPC(closure:array_bag_echo)"
          (SmtResource.step_clock Timeout.apply
            (SmtResource.scaled_time
              SmtResource.max_hypothesis_entailment_time)
            (fn _ => SmtResource.raise_limit "array_bag_echoes"
              "bag echo timeout") prove) hyp)
        handle failure as Feedback.HOL_ERR detail =>
          if SmtResource.is_limit detail then raise failure
          else Exn.Exn failure
    in
      fn hyp => Exn.release
        (SmtPointerTable.memo cache hyp (fn () => checked hyp))
    end

  (* cvc5's preprocessing can expose canonical arithmetic spellings, record
     and datatype eliminators, and FP bit representations in a proof
     assumption while the HOL goal retains its surface form.  Discharge only
     hypotheses that follow from the original replay context; this is a
     checked normalization bridge, never an assumption drop. *)
  fun remove_extra_hyps retry (asl, g, thm) =
    let
      val context = boolSyntax.mk_neg g :: asl
      val expected = HOLset.addList (Term.empty_tmset, context)
      val bad_hyps = HOLset.difference (Thm.hypset thm, expected)
      val reuse_context = HOLset.numItems bad_hyps > 1
      val index_context = index_hypotheses reuse_context context
      (* Match assumptions only after both sides pass through the same proved
         canonical conversion.  In particular, this absorbs cvc5's SMT-LIB
         ceiling-as-negated-floor spelling without a dedicated bridge rung. *)
      val canonical_context = index_context
        (SmtReplayCanon.cpc_canon_rule o Thm.ASSUME)
      val lexical_conv = Conv.THENC
        (Library.lexical_let_conv, SmtReplayCanon.cpc_canon_conv)
      val lexical_context = index_context
        (Conv.CONV_RULE lexical_conv o Thm.ASSUME)
      val has_lexical_let = Susp.delay (fn () =>
        List.exists (Library.contains_const boolSyntax.let_tm) context)
      fun prove_canonical_hyp hyp =
        let
          fun lexical () =
            if Susp.force has_lexical_let then
              lexical_context (lexical_conv hyp)
            else raise ERR "remove_extra_hyps" "no lexical LET in context"
          val theorem = SmtResource.or_else
            (fn () => canonical_context (SmtReplayCanon.cpc_canon_conv hyp))
            lexical
        in
          profile_event "CPC(canon:assumption-interface)";
          theorem
        end
      val fp_context = Susp.delay (fn () =>
        List.exists SmtFpProve.has_fp_theory_term context)
      fun prove_fp_hyp hyp =
        profile "CPC(remove_extra_hyps:fp_special_values)"
          Tactical.TAC_PROOF
          ((context, hyp),
           bossLib.FULL_SIMP_TAC (bossLib.srw_ss())
             [smtfloatTheory.smtfp_bits_nan,
              smtfloatTheory.smtfp_bits_pzero,
              smtfloatTheory.smtfp_bits_nzero,
              smtfloatTheory.smtfp_bits_pinf,
              smtfloatTheory.smtfp_bits_ninf,
              smtfloatTheory.smtfp_is_finite_expansion])
      val vars = SmtReplayCanon.new_pointer_table ()
      fun free_vars term = SmtPointerTable.memo vars term (fn () =>
        SmtReplayImport.free_variables_dag_using
          SmtResource.admit_binder_opening term)
      val context_vars = Susp.delay (fn () => List.foldl
        (fn (term, names) => HOLset.union (names, free_vars term))
        Term.empty_tmset context)
      val premises = Susp.delay (fn () => List.map Thm.ASSUME context)
      fun remove_hyp (hyp, result) =
        let
          fun general () = SmtStepProve.prove (Susp.force premises) hyp
          fun prove () =
            if SmtFpProve.has_fp_theory_term hyp orelse Susp.force fp_context
            then SmtResource.or_else (fn () => prove_fp_hyp hyp) general
            else general ()
        in
          SmtResource.or_else
            (fn () => Drule.PROVE_HYP
              (profile "CPC(remove_extra_hyps:canonical_assumption)"
                prove_canonical_hyp hyp) result)
            (fn () => SmtResource.or_else
              (fn () => instantiate_isolated_definition free_vars context_vars
                (hyp, result))
              (fn () => Drule.PROVE_HYP (prove ()) result))
          handle Feedback.HOL_ERR holerr =>
            case Option.join (Lib.total (retry hyp) result) of
              SOME theorem => theorem
            | NONE => raise ERR "remove_extra_hyps"
                ("cannot discharge extra hypothesis " ^
                 Library.term_to_string hyp ^ ": " ^ Feedback.message_of holerr)
        end
    in
      HOLset.foldl remove_hyp thm bad_hyps
    end

  (* A hypothesis entailment past its CPU-time budget fails that attempt. *)
  fun with_entailment_time function f x =
    let val budget = SmtResource.scaled_time
          SmtResource.max_hypothesis_entailment_time
    in
      SmtResource.step_clock SmtThreadClock.apply_within_budget budget
        (fn _ => SmtResource.raise_limit function
          ("more than " ^ LargeInt.toString (Time.toSeconds budget) ^
           " s of CPU time")) f x
    end

  fun reset_fp_memos () =
    (fp_canonical_fact_laws () := Redblackmap.mkDict Type.compare;
     fp_atom_lowerings () := Redblackmap.mkDict Term.compare;
     fp_boolean_atom_normalizations () := Redblackmap.mkDict Term.compare;
     fp_source_checks () := NONE;
     fp_atom_bridge_laws () := [])

  (* An assignment's checked bridges share hints, but rejected assignments
     must not retain normalization intermediates for the next candidate.
     Restore the parent on either exit; word hints and Work are untouched. *)
  fun with_fp_assignment_memos action input =
    let
      val facts = !(fp_canonical_fact_laws ())
      val lowerings = !(fp_atom_lowerings ())
      val booleans = !(fp_boolean_atom_normalizations ())
      val bridges = !(fp_atom_bridge_laws ())
      val checks = !(fp_source_checks ())
      fun restore () =
        (fp_canonical_fact_laws () := facts;
         fp_atom_lowerings () := lowerings;
         fp_boolean_atom_normalizations () := booleans;
         fp_source_checks () := checks;
         fp_atom_bridge_laws () := bridges)
      fun run () =
        (reset_fp_memos ();
         fp_source_checks () := SOME (new_source_checks ());
         CPC_ProofParser.with_cpc_shell_scope action input)
    in Portable.finally restore run () end

  fun reset_replay_memos () =
    (reset_fp_memos ();
     graph_node_normalizer () := (if Library.no_fastpath () then NONE
       else SOME (Susp.delay new_graph_node_normalizer));
     constructor_laws () := (if Library.no_fastpath () then NONE else
       SOME (List.tabulate (max_constructor_inputs,
                            fn _ => Term.genvar Type.bool),
             SmtSkeletonProve.new_sat_context ()));
     SmtWordGraph.clear_shared_schemas ())

in

  fun no_fp_word_import_retry _ _ = NONE

  val prove_boolean_circuit =
    prove_boolean_circuit_tautology
  val sharing_aware_aconv = shared_aconv
  val compact_word_target = compact_word_target
  val word_circuit_node_conversion = word_circuit_node_conversion

  (* The repaired CPC producer supplies the FP operand at every
     private-component occurrence.  Parsing keeps a small variable as an
     internal abbreviation so ordinary CPC congruence and transitivity do
     not repeatedly traverse a large Skolem term.  Eliminate all such
     abbreviations in one checked kernel instantiation before any deferred
     FP premise is discharged. *)
  local
    structure G = SmtReplayGraph
    structure R = SmtReplayResolve
  in
  fun cpc_fp_private_substitutions bindings =
    let
      fun unary theory name argument =
        let
          val constant = Term.prim_mk_const {Thy = theory, Name = name}
          val (domain, _) = Type.dom_rng (Term.type_of constant)
          val instantiation = Type.match_type domain (Term.type_of argument)
        in Term.mk_comb (Term.inst instantiation constant, argument) end
      fun application theory name arguments =
        let
          fun apply (argument, function) =
            let
              val (domain, _) = Type.dom_rng (Term.type_of function)
              val instantiation =
                Type.match_type domain (Term.type_of argument)
            in Term.mk_comb (Term.inst instantiation function, argument) end
        in
          List.foldl apply
            (Term.prim_mk_const {Thy = theory, Name = name}) arguments
        end
      fun selector name source =
        unary "binary_ieee" ("recordtype.float.seldef." ^ name)
          (unary "smtfloat" "smtfp_rep" source)
      fun predicate name source = unary "smtfloat" name source
      fun witness ({marker, kind, source} :
          CPC_ProofParser.cpc_fp_private_binding) =
        let
          val zero = predicate "smtfp_is_zero" source
          val nan = predicate "smtfp_is_nan" source
          val inf = predicate "smtfp_is_infinite" source
          val special = boolSyntax.mk_disj
            (zero, boolSyntax.mk_disj (nan, inf))
          val exponent = selector "Exponent" source
          val fraction = selector "Significand" source
          val shape = wordsSyntax.mk_word_L (wordsSyntax.dim_of marker)
          val replacement =
            if kind = "@fp.SIGN" then selector "Sign" source
            else if kind = "@fp.EXPONENT" then
              application "smtfloatReplayWord"
                "smtfp_cvc_unpacked_exponent"
                [special, exponent, fraction, shape]
            else if kind = "@fp.SIGNIFICAND" then
              application "smtfloatReplayWord"
                "smtfp_cvc_unpacked_significand"
                [special, exponent, fraction, shape]
            else if kind = "@fp.ZERO" then
              SmtLib_Theories.mk_bbterm [zero]
            else if kind = "@fp.NAN" then
              SmtLib_Theories.mk_bbterm [nan]
            else if kind = "@fp.INF" then
              SmtLib_Theories.mk_bbterm [inf]
            else raise ERR "instantiate_cpc_fp_private_markers"
              ("unknown explicit private FP component " ^ kind)
          val _ = Type.compare
            (Term.type_of marker, Term.type_of replacement) = EQUAL orelse
            raise ERR "instantiate_cpc_fp_private_markers"
              (kind ^ " witness has the wrong type")
        in {redex = marker, residue = replacement} end
      (* Resolve the finite witness-assignment DAG, not native expanded
         terms. Import has no application-DAG cutoff; abstractions alone
         use the legacy binder-opening bound before any dest_abs. The
         existing resolver memoizes constructors without per-node FV sets.
         The binder adapter bounds inputs, resolved free images and output
         before native closure. This is not an unbounded binder-substitution
         path; no cut substitution scans a large witness image. *)
      fun compact () =
        let
          val graph = G.new ()
          val root = G.root_scope graph
          (* Declare flexibility BEFORE importing any source references.
             Lexical binder bindings still shadow these aliases. *)
          val declarations = List.map
            (fn ({marker,...} : CPC_ProofParser.cpc_fp_private_binding) =>
              (marker,G.variable graph root G.SolverFlexible marker)) bindings
          val scope = G.new_scope graph root declarations
          val limit = SmtResource.max_bv_replay_term_nodes
          val opened = ref (Redblackmap.mkDict Int.compare)
          fun admit node = case Redblackmap.peek (!opened,G.node_id node) of
              SOME result => result
            | NONE =>
                let
                  val result = case G.view graph node of
                      G.OpaqueRetained =>
                        #node (G.admit_binder graph scope limit
                          (G.representative graph node))
                    | G.Application (operator,operand) =>
                        let val left = admit operator
                            val right = admit operand
                        in if left = operator andalso right = operand then
                             node
                           else G.application graph scope (left,right) end
                    | _ => node
                  val _ = opened := Redblackmap.insert
                    (!opened,G.node_id node,result)
                in result end
          fun import term = admit (#node (G.import_uncapped graph scope term))
          val operands = List.map
            (fn ({source,...} : CPC_ProofParser.cpc_fp_private_binding) =>
              import source) bindings
          val assignments = ListPair.map
            (fn ((_,variable),binding) =>
              {variable=variable,residue=import (#residue (witness binding))})
            (declarations,bindings)
          fun binder {node,resolve} =
            SOME (#1 (SmtReplayUnifyBinder.normalize_raw graph scope
              {node=node,resolve=resolve,limit=limit}))
          val resolution = case R.prepare_using graph scope binder
              {flexible=List.map #2 declarations,assignments=assignments,
               roots=operands,preserved=[]} of
              R.Resolved result => result
            | R.Refused _ => raise ERR "instantiate_cpc_fp_private_markers"
                "private FP witness DAG could not be resolved"
          fun normalized
              (binding : CPC_ProofParser.cpc_fp_private_binding,operand) =
            let val resolved = R.node resolution operand
            in witness {marker= #marker binding,kind= #kind binding,
              (* Preserve the exact native operand on independent paths. *)
              source=if resolved = operand then #source binding
                     else G.representative graph resolved} end
        in ListPair.map normalized (bindings,operands) end
    in case bindings of
        [] => []
      | [binding] => [witness binding]
      | _ => compact ()
    end
  end

  fun instantiate_cpc_fp_private_bindings
      (bindings : CPC_ProofParser.cpc_fp_private_binding list) theorem =
    if List.null bindings then theorem else
    let
      (* Definitions may be unused in the actual proof. Select the required
         witness closure before opening any operand, especially an unused
         opaque binder. Retain the exact DAG scan and first diagnostic of
         final private-Hyp exclusion. A bound alias must not
         select its explicit operand. Dependency metadata grants no proof. *)
      val required = ref Term.empty_varset
      val declarations = HOLset.addList
        (Term.empty_varset,List.map #marker bindings)
      (* Project the native FV accumulator onto these declarations. Each
         private marker keeps its typed identity; all other variables share
         one disposable class. In particular, FVL must not compare two
         unrelated annotations: experimental Type.compare unfolds shared
         types. Membership compares only against the finite private word
         types, including for differently typed namesakes. Native binder
         deletion can affect only its own class, never a private namesake.
         This set is discovery metadata, not a theorem or an FV inventory. *)
      fun dependency_compare (left,right) =
        case (HOLset.member (declarations,left),
              HOLset.member (declarations,right)) of
          (true,true) => Term.var_compare (left,right)
        | (true,false) => LESS
        | (false,true) => GREATER
        | (false,false) => EQUAL
      fun collect term =
        let
          val candidates = ref Term.empty_varset
          val has_binder = ref false
          fun add found variable =
            if Term.is_var variable andalso
               HOLset.member (declarations,variable) then
              found := HOLset.add (!found,variable) else ()
          val _ = SmtResource.app_dag
            (fn node => (add candidates node;
              if Term.is_abs node then has_binder := true else ())) term
          (* Keep the scan on the ORIGINAL syntax. Alpha-renaming bound
             aliases can rebuild shared bodies.  Only on binder paths with
             candidates, prune abstractions from a second DAG walk and use
             projected stock FVL on them. No binder is opened here. *)
          fun prune node =
            Term.is_abs node andalso
            (HOLset.app (add required)
               (Term.FVL [node] (HOLset.empty dependency_compare));
             true)
        in
          if !has_binder andalso not (HOLset.isEmpty (!candidates)) then
            SmtResource.app_dag_with_pruning prune (add required) term
          else required := HOLset.union (!required,!candidates)
        end
      val _ = List.app collect (Thm.concl theorem :: Thm.hyp theorem)
      fun discover pending selected =
        let val (needed,rest) = List.partition
              (fn {marker,...} => HOLset.member (!required,marker)) pending
        in if List.null needed then selected else
          (if List.null rest then () else
             List.app (collect o #source) needed;
           discover rest (needed @ selected)) end
      val selected = discover bindings []
      (* Keep declaration order, including for the single-binding path. *)
      val selected_markers = HOLset.addList
        (Term.empty_varset,List.map #marker selected)
      val substitutions = cpc_fp_private_substitutions
        (List.filter (fn {marker,...} =>
          HOLset.member (selected_markers,marker)) bindings)
    in if List.null substitutions then theorem
      else observed_inst substitutions theorem
    end

  fun instantiate_cpc_fp_private_markers theorem =
    instantiate_cpc_fp_private_bindings
      (CPC_ProofParser.cpc_fp_private_bindings ()) theorem

  (* Older CPC producers omit the operand on private FP components.  Each
     occurrence is a fresh internal bitvector, not the same nullary HOL
     constant as another occurrence with the same printed spelling.
     Classifications and comparisons constrain the possible operands. Only
     accept an assignment after a kernel proof of every FP bridge. *)
  fun validate_cpc_fp_private_sources allowed =
    (* Without a registered marker there is nothing to find, and the walk
       would copy every binder body it opens. *)
    if not (CPC_ProofParser.cpc_fp_private_markers_registered ()) then ()
    else if List.exists
      (SmtResource.exists_dag CPC_ProofParser.is_cpc_fp_private_marker)
      (HOLset.listItems allowed)
    then
      raise ERR "instantiate_cpc_fp_unbound_markers"
        "private FP component occurs in the original proof context"
    else ()

  (* A Skolem choice may contain a very large quantified input formula.
     Do not open its binders to substitute unrelated circuit variables. *)
  fun fp_binder_affected substitutions binder =
    let val free = SmtReplayImport.free_variables_dag binder in
      List.exists (fn {redex, residue} => HOLset.member (free, redex))
        substitutions
    end

  (* Build a candidate instance and its conditional equality together.
     Replaying the exact right side preserves sharing through the cut.
     Independently rebuilding it at the end can require comparing entire
     Skolem bodies under each occurrence of a circuit input. *)
  fun cpc_fp_bridge_equality substitutions original =
    let
      val admission = SmtSkeletonProve.new_type_admission_context ()
      val maximum = SmtResource.scaled SmtResource.max_bitblast_term_nodes
      val memo = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 1, plateau = 4093}
      val visited = ref 0
      val _ = List.app (fn {redex,residue} =>
        (if Term.is_var redex then () else raise ERR
           "cpc_fp_term_substitution" "expected variable substitution";
         ignore (#full_type admission (Term.type_of redex));
         ignore (#full_type admission (Term.type_of residue));
         if #type_id admission (Term.type_of redex) =
             #type_id admission (Term.type_of residue) then ()
         else raise ERR "cpc_fp_term_substitution" "substitution Type"))
        substitutions
      fun variable current =
        case List.find (fn {redex,...} =>
            Portable.pointer_eq (redex,current)) substitutions of
          SOME {residue,...} => residue
        | NONE =>
            (case List.find (fn {redex,...} =>
                #1 (Term.dest_var redex) = #1 (Term.dest_var current) andalso
                #type_id admission (Term.type_of redex) =
                  #type_id admission (Term.type_of current)) substitutions of
               SOME {residue,...} => residue
             | NONE => current)
      fun or_refl term NONE = Thm.REFL term
        | or_refl _ (SOME proof) = proof
      fun walk current =
        SmtPointerTable.memo memo current (fn () =>
          let
            val _ = visited := !visited + 1
            val _ = SmtResource.check_effective_limit
              "cpc_fp_term_substitution" maximum (!visited)
            val result =
              if Term.is_var current then
                let val image = variable current in
                  if Portable.pointer_eq (current,image) then (current,NONE)
                  else (image,SOME (Thm.ASSUME
                    (boolSyntax.mk_eq (current,image))))
                end
              else if Term.is_comb current then
                let
                  val (operator,operand) = Term.dest_comb current
                  val (function,left) = walk operator
                  val (argument,right) = walk operand
                  val _ = ignore (#full_type admission
                    (Term.type_of function))
                  val _ = ignore (#full_type admission
                    (Term.type_of argument))
                in case (left,right) of
                    (NONE,NONE) => (current,NONE)
                  | _ =>
                      let
                        val proof = SmtSkeletonProve.anchor_left current
                          (Thm.MK_COMB (or_refl operator left,
                                        or_refl operand right))
                        val image = CPC_ProofParser.intern_cpc_shell
                          (boolSyntax.rhs (Thm.concl proof))
                      in (image,SOME (SmtSkeletonProve.anchor_right
                           image proof)) end
                end
              else if Term.is_abs current andalso
                      fp_binder_affected substitutions current then
                let
                  (* Admit both the range-Type/count-only programme and
                     all annotation Types before native binder work. *)
                  val _ = Option.isSome
                      (#raw_size admission maximum current) orelse
                    SmtResource.node_limit "cpc_fp_term_substitution" maximum
                  val _ = #admit_abstraction admission
                    "cpc-fp-substitution-binder" current
                  val (binder,body) = Term.dest_abs current
                  val proof = SmtSkeletonProve.anchor_left current
                    (Thm.ABS binder (or_refl body (#2 (walk body))))
                in (boolSyntax.rhs (Thm.concl proof),SOME proof) end
              else (current,NONE)
          in result end)
    in or_refl original (#2 (walk original)) end

  (* Cut the original hypotheses before INST so only the small witness
     equations remain. Each resolved witness is independent of the private
     markers, so the kernel can discharge its equation by reflexivity. *)
  fun instantiate_cpc_fp_bridge_instances substitutions instances theorem =
    let
      val reduced = List.foldl (fn (proof,current) =>
        Drule.PROVE_HYP proof current) theorem instances
      val instantiated = Thm.INST substitutions reduced
      fun remove ({redex,residue},current) =
        Drule.PROVE_HYP (Thm.REFL residue) current
    in List.foldl remove instantiated substitutions end

  fun instantiate_cpc_fp_unbound_markers state allowed theorem =
    case CPC_ProofParser.cpc_fp_private_unbound_markers () of
      [] => theorem
    | registered => let
      val kinds =
        ["@fp.SIGN", "@fp.EXPONENT", "@fp.SIGNIFICAND",
         "@fp.ZERO", "@fp.NAN", "@fp.INF"]
      fun unique terms = List.rev (List.foldl
        (fn (term, kept) =>
          if List.exists (Term.aconv term) kept then kept
          else term :: kept) [] terms)
      (* Only free components can be instantiated. Share the free-variable
         scan for each obligation, including its opaque Skolem binders. *)
      fun markers term =
        let val vars = SmtReplayImport.free_variables_dag term
        in List.filter (fn (m, _) => HOLset.member (vars, m)) registered end
      val extra = HOLset.listItems
        (HOLset.difference (Thm.hypset theorem, allowed))
      val obligations = List.map (fn h => (h, markers h)) extra
      val all_markers = unique (List.map #1
        (List.concat (List.map #2 obligations)))
      fun classified_source term =
        let
          val (head, arguments) = boolSyntax.strip_comb term
          val {Thy, Name, ...} = Term.dest_thy_const head
        in
          case (Thy, Name, arguments) of
            ("smtfloat", "smtfp_is_zero", [source]) =>
              SOME ("@fp.ZERO", source)
          | ("smtfloat", "smtfp_is_nan", [source]) =>
              SOME ("@fp.NAN", source)
          | ("smtfloat", "smtfp_is_infinite", [source]) =>
              SOME ("@fp.INF", source)
          | _ => NONE
        end handle Feedback.HOL_ERR _ => NONE
      fun anchor atom encoding =
        case classified_source atom of
          NONE => NONE
        | SOME (kind, source) =>
            (case List.filter (fn (_, found_kind) =>
                found_kind = kind) (markers encoding) of
               [(marker, _)] => SOME
                 ({marker = marker, kind = kind, source = source} :
                   CPC_ProofParser.cpc_fp_private_binding)
             | _ => NONE)
      fun anchors hypothesis =
        case Lib.total boolSyntax.dest_eq hypothesis of
          SOME (left, right) =>
            List.mapPartial Lib.I
              [anchor left right, anchor right left]
        | NONE => []
      val fixed = List.concat (List.map anchors extra)
      fun fixed_source marker =
        case List.filter (fn binding =>
            Term.aconv (#marker binding) marker) fixed of
          [] => NONE
        | first :: rest =>
            if List.all (fn binding =>
                Term.aconv (#source binding) (#source first)) rest then
              SOME (#source first)
            else raise ERR "instantiate_cpc_fp_unbound_markers"
              "inconsistent private FP classification anchors"
      fun bridge_atom hypothesis =
        case Lib.total boolSyntax.dest_eq hypothesis of
          SOME (left, right) => List.find SmtFpGraph.lower_atom_domain
            [left, right, hypothesis]
        | NONE => NONE
      val atoms = List.mapPartial (fn (hypothesis, fields) =>
        Option.map (fn atom => (hypothesis, fields, atom))
          (bridge_atom hypothesis)) obligations
      val operation_costs = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 7, plateau = 4093}
      (* Cache subterms by identity, while counting each argument occurrence
         towards the unfolded cost used to order bridges. *)
      fun cost term =
        if boolSyntax.is_select term orelse not (Term.is_comb term) then 0
        else case SmtPointerTable.lookup operation_costs term of
          SOME total => total
        | NONE =>
            let
              val (head, arguments) = boolSyntax.strip_comb term
              val own =
                if Term.is_const head then
                  let val {Thy, Name, ...} = Term.dest_thy_const head
                  in if Thy = "smtfloat" andalso
                       List.exists (fn operation => Name = operation)
                         ["smtfp_add", "smtfp_sub", "smtfp_mul",
                          "smtfp_div", "smtfp_fma", "smtfp_sqrt"]
                     then 1 else 0 end
                else 0
              val total = own + List.foldl
                (fn (argument, total) => cost argument + total) 0 arguments
              val _ = SmtPointerTable.insert operation_costs term total
            in total end
      (* Cheap atom bridges filter impossible private-symbol assignments
         before the shared arithmetic circuits are lowered.  Every bridge
         is still checked before a witness assignment can be selected. *)
      datatype bridge_result = BridgeProved of Thm.thm | BridgeRejected
      fun order_bridges goals = Listsort.sort
        (fn ((_, _, left, _), (_, _, right, _)) =>
          Int.compare (Portable.HOLSusp.force left,
                       Portable.HOLSusp.force right))
        (List.map (fn (hypothesis, fields, atom) => (hypothesis,
           HOLset.addList (Term.empty_varset, List.map #1 fields),
           Portable.HOLSusp.delay (fn () => cost atom),
           ref (Redblackmap.mkDict (Lib.list_compare Int.compare)))) goals)
      val atom_bridges = order_bridges atoms
      val word_bridges = order_bridges
        (List.mapPartial (fn (hypothesis,fields) =>
        case Lib.total boolSyntax.dest_eq hypothesis of
          SOME (left,_) =>
            if not (List.null fields) andalso
               wordsSyntax.is_word_type (Term.type_of left) then
              SOME (hypothesis,fields,hypothesis)
            else NONE
        | NONE => NONE) obligations)
      val witness_index = SmtResource.new_bounded_term_index_with_types
        {admit_binder=fn _ => false, intern_type=NONE} Array.maxLen
      val trace_full = cpc_trace_full ()
      fun trace_private message =
        if trace_full then
          (Feedback.HOL_MESG ("CPC private FP " ^ message ());
           TextIO.flushOut TextIO.stdOut)
        else ()
      fun valid bridges bindings = with_fp_assignment_memos (fn bindings =>
        let
          val substitutions = cpc_fp_private_substitutions bindings
          fun check (hypothesis, fields, cost, cache) =
            let
              (* Resolve all bindings before projecting onto this theorem's
                 free markers. A witness can itself depend on another
                 binding. The state, premises and proof budget are fixed. *)
              val relevant = List.filter (fn {redex, ...} =>
                HOLset.member (fields, redex)) substitutions
              val ordered = Listsort.sort
                (fn (left, right) =>
                  Term.var_compare (#redex left, #redex right)) relevant
              fun index [] ids = SOME (List.rev ids)
                | index ({redex,residue} :: rest) ids =
                    case (witness_index redex, witness_index residue) of
                      (SOME name, SOME image) => index rest (image::name::ids)
                    | _ => NONE
              val key = index ordered []
              fun remember result =
                case key of
                  NONE => ()
                | SOME key => cache := Redblackmap.insert (!cache,key,result)
              fun prove () =
                let
                  val _ = trace_private (fn () =>
                    ("bridge cost=" ^
                     Int.toString (Portable.HOLSusp.force cost) ^ " begin"))
                  val transport = cpc_fp_bridge_equality relevant hypothesis
                  val instance = boolSyntax.rhs (Thm.concl transport)
                  val proof = with_entailment_time
                    "instantiate_cpc_fp_unbound_markers"
                    (fn () => SmtResource.scoped_rung (fn error => raise error)
                      (fn () => SmtSkeletonProve.exact_conclusion instance
                        (replay_trust_admitted_mode true
                          (SmtDatatypeProve.default_admission ())
                          false true state [] instance))
                      SmtResource.Budgeted) ()
                  val _ = trace_private (fn () =>
                    "bridge proved at exact source endpoint")
                in
                  if Term.aconv (Thm.concl proof) instance andalso
                     HOLset.isSubset (Thm.hypset proof, allowed) then
                    let val proof = Thm.EQ_MP (Thm.SYM transport) proof
                    in remember (BridgeProved proof); SOME proof end
                  else NONE
                end
                handle FpBindingCounterexample =>
                  (remember BridgeRejected; raise FpBindingCounterexample)
            in case Option.mapPartial
                (fn key => Redblackmap.peek (!cache,key)) key of
                 SOME (BridgeProved proof) => SOME proof
               | SOME BridgeRejected => raise FpBindingCounterexample
               | NONE => prove ()
            end
          fun prove [] proofs = SOME (substitutions,List.rev proofs)
            | prove (bridge :: rest) proofs =
                case check bridge of
                  NONE => NONE
                | SOME proof => prove rest (proof :: proofs)
        in prove bridges [] end
        (* An inconclusive assignment publishes no proof. Another finite
           assignment still needs every bridge independently checked.  A
           bridge past its time budget rejects only this assignment; an
           interrupt, including an outer budget's, propagates. *)
        handle FpBindingCounterexample =>
          (trace_private (fn () => "bridge abstraction counterexample"); NONE)
             | Feedback.HOL_ERR holerr =>
          (trace_private (fn () => "bridge failed: " ^
             Feedback.message_of holerr); NONE)) bindings
      val candidate_index = ref 0
      fun check bridges candidate =
        (candidate_index := !candidate_index + 1;
         trace_private (fn () => "candidate " ^
           Int.toString (!candidate_index));
         if trace_full then
           List.app (fn binding => trace_private (fn () =>
             #kind binding ^ " " ^
             Library.term_to_string (#marker binding) ^ " -> " ^
             Library.term_to_string (#source binding))) candidate
         else ();
         valid bridges candidate)

      (* A well-formedness obligation for one unpacked value mentions one
         marker of each kind. Try these components together. A marker can
         occur in several comparison bridges, so intersect their operand
         sets. These are only search hints: valid checks every bridge. *)
      fun tuple (_, fields) =
        if List.length fields = List.length kinds andalso
           List.all (fn k => List.exists (fn (_, j) => j = k) fields) kinds
        then SOME fields else NONE
      fun supports (_, [], _) = NONE
        | supports (_, fields, atom) =
            SOME (List.map #1 fields, fp_bridge_sources atom)
      val candidate_domain = Portable.HOLSusp.delay (fn () =>
        let
          val tuples = List.mapPartial tuple obligations
          val covered = List.map #1 (List.concat tuples)
          val complete = List.length covered = List.length all_markers
            andalso List.length (unique covered) = List.length all_markers
          val operands = if complete then List.mapPartial supports atoms else []
          val sources = unique (List.map #source fixed)
        in {tuples=tuples,complete=complete,
            operands=operands,sources=sources} end)

      (* A generic witness must discharge each of its outstanding equations.
         Constant functions vary the observed result independently of a
         side that does not mention the function. An outstanding equation
         that ties its value must itself be proved from the allowed context.
         Witnesses can introduce the function only through their sources. *)
      fun independent_bridge () =
        let
          val context = Portable.HOLSusp.delay (fn () =>
            let
              val {operands,sources,...} =
                Portable.HOLSusp.force candidate_domain
              val hypotheses = HOLset.listItems
                (HOLset.union (allowed,#asserted_hyps state))
                  @ scoped_hypotheses state
              val possible = sources @ List.concat (List.map #2 operands)
            in SmtReplayImport.FVL_dag (hypotheses @ possible)
              Term.empty_varset
            end)
          fun opposite_results observe ty =
            let
              fun observe_closed name =
                let
                  val value = Term.prim_mk_const {Thy="smtfloat",Name=name}
                  val instance = Term.inst (Type.match_type
                    (Term.type_of value) ty) value
                  val proof = SmtFpProve.ground_eval_conv
                    (Term.mk_comb (observe,instance))
                in SOME (boolSyntax.rhs (Thm.concl proof)) end
                handle Feedback.HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
              fun differs yes no [] = yes andalso no
                | differs yes no (name::rest) =
                    if yes andalso no then true
                    else case observe_closed name of
                      NONE => differs yes no rest
                    | SOME term => differs
                        (yes orelse Term.same_const term boolSyntax.T)
                        (no orelse Term.same_const term boolSyntax.F) rest
            in differs false false
              ["smtfp_pzero","smtfp_nan","smtfp_pinf",
               "smtfp_nzero","smtfp_ninf"]
            end
          val pending_values = case #private_const_hyps state of
              NONE => []
            | SOME facts => HOLset.listItems
                (HOLset.intersection (!facts,Thm.hypset theorem))
          fun free_application source other =
            let val (operator,args) = boolSyntax.strip_comb source in
              if not (List.null args) andalso Term.is_var operator andalso
                 not (is_private_const operator) andalso
                 not (HOLset.member (Portable.HOLSusp.force context,operator))
                 andalso not (HOLset.member
                   (SmtReplayImport.free_variables_dag other,operator))
              then SOME operator else NONE
            end
          fun required_value_equation operator =
            let
              fun matches (candidate,other) =
                SmtFpGraph.is_fp_input candidate andalso
                (case free_application candidate other of
                   SOME head => Term.aconv head operator
                 | NONE => false)
              fun required equation =
                case Lib.total boolSyntax.dest_eq equation of
                  SOME (left,right) =>
                    matches (left,right) orelse matches (right,left)
                | NONE => false
            in List.exists required pending_values end
          fun independent observation other =
            case boolSyntax.strip_comb observation of
              (observe,[source]) =>
                if not (SmtFpGraph.lower_atom_domain observation) then false
                else
                  (case free_application source other of
                     NONE => false
                   | SOME operator =>
                       let
                         val ty = Term.type_of source
                         (* A varying observation also distinguishes the
                            values in a required equation for the function. *)
                       in opposite_results observe ty andalso
                         (required_value_equation operator orelse
                          not (List.exists (fn term => HOLset.member
                            (SmtReplayImport.free_variables_dag term,operator))
                            pending_values))
                       end)
            | _ => false
          fun impossible (goal,fields,_) =
            if List.null fields then false
            else
              let val (left,right) = boolSyntax.dest_eq goal
              in independent left right orelse independent right left end
        in List.exists impossible atoms end

      fun candidates bridges =
        let
          val {tuples,complete,operands,sources} =
            Portable.HOLSusp.force candidate_domain
          fun available fields =
            let
              fun relevant (ms, _) = List.exists (fn (m, _) =>
                List.exists (Term.aconv m) ms) fields
              val sets = List.map (fn source => [source])
                  (List.mapPartial (fixed_source o #1) fields) @
                List.map #2 (List.filter relevant operands)
              fun intersect (xs, ys) =
                List.filter (fn y => List.exists (Term.aconv y) xs) ys
            in case sets of [] => sources
              | first :: rest => List.foldl intersect first rest end
          fun search [] chosen = check bridges chosen
            | search ((fields, choices) :: remaining) chosen =
              let
                fun attempt [] = NONE
                  | attempt (source :: rest) =
                    let
                      fun used {kind, source = saved, ...} =
                        Term.aconv saved source andalso
                        List.exists (fn (_, k) => kind = k) fields
                      fun bind (marker, kind) =
                        {marker = marker, kind = kind, source = source}
                    in
                      if List.exists used chosen then attempt rest
                      else case search remaining
                          (List.map bind fields @ chosen) of
                        NONE => attempt rest
                      | result => result
                    end
              in attempt choices end
          fun separate kind = List.map (fn m =>
            ([(m, kind)], case fixed_source m of
                SOME src => [src] | NONE => sources))
            (List.map #1 (List.filter (fn (m, k) =>
              k = kind andalso List.exists (Term.aconv m) all_markers)
              registered))
          val grouped = if complete then
              search (List.map (fn t => (t, available t)) tuples) []
            else NONE
        in case grouped of SOME result => SOME result
          | NONE => search (List.concat (List.map separate kinds)) []
        end
      fun witnesses () =
        if independent_bridge () then
          raise ERR "instantiate_cpc_fp_unbound_markers"
            "private FP bridge depends on an unconstrained function result"
        else
          let
            (* Prefer a witness that already checks its word obligations.
               If this attempt declines, retain the original contextual
               closure, which may discharge more than the circuit prover. *)
            val complete =
              if List.null word_bridges then NONE
              else candidates (word_bridges @ atom_bridges)
          in
            case complete of SOME result => result
            | NONE =>
                (case candidates atom_bridges of SOME result => result
                 | NONE => raise ERR "instantiate_cpc_fp_unbound_markers"
                     "no checked assignment discharges private FP bridges")
          end
    in
      if List.null all_markers then theorem
      else
        let
          val (substitutions,proofs) = witnesses ()
          val _ = trace_private (fn () => "cutting checked bridge hypotheses")
          val result = instantiate_cpc_fp_bridge_instances substitutions
            proofs theorem
          val _ = trace_private (fn () => "witness sequent instantiated")
        in result end
    end

  fun instantiate_cpc_private_constants state allowed theorem =
    case #private_const_hyps state of
      NONE => theorem
    | SOME obligations => if HOLset.isEmpty (!obligations) then theorem else
    let
      val allowed_fvs = SmtReplayImport.FVL_dag
        (HOLset.listItems allowed) Term.empty_tmset
      (* Removing equal trailing arguments recovers the fresh function's
         defining substitution without assuming function extensionality. *)
      fun peel (left, right) =
        if is_private_const left then SOME (left, right)
        else if Term.is_comb left andalso Term.is_comb right andalso
                Term.aconv (Term.rand left) (Term.rand right) then
          peel (Term.rator left, Term.rator right)
        else NONE
      fun candidate conclusion_fvs obligation =
        let
          val (left, right) = boolSyntax.dest_eq obligation
          val binding = case peel (left, right) of
              SOME binding => SOME binding
            | NONE => peel (right, left)
          fun admissible (variable, replacement) =
            Term.type_of variable = Term.type_of replacement andalso
            not (HOLset.member (allowed_fvs, variable)) andalso
            not (HOLset.member (conclusion_fvs, variable)) andalso
            not (HOLset.member (SmtReplayImport.FVL_dag [replacement]
              Term.empty_tmset, variable))
        in
          case binding of
            SOME binding => if admissible binding then SOME binding else NONE
          | NONE => NONE
        end
        handle Feedback.HOL_ERR _ => NONE
      fun discharge_reflexive (obligation, result) =
        if not (HOLset.member (Thm.hypset result, obligation)) then result
        else
          let val (left, right) = boolSyntax.dest_eq obligation
          in if Term.aconv left right then
            Drule.PROVE_HYP (Thm.REFL left) result
          else result end
          handle Feedback.HOL_ERR _ => result
      fun close obligations theorem =
        let
          val theorem = HOLset.foldl discharge_reflexive theorem obligations
          val live = HOLset.intersection (obligations, Thm.hypset theorem)
          val conclusion_fvs = SmtReplayImport.FVL_dag
            [Thm.concl theorem] Term.empty_tmset
          fun find [] = NONE
            | find (obligation :: rest) =
                case candidate conclusion_fvs obligation of
                  SOME binding => SOME binding
                | NONE => find rest
        in
          case find (HOLset.listItems live) of
            NONE => theorem
          | SOME (variable, replacement) =>
              let
                val substitution = [{redex = variable, residue = replacement}]
                val theorem = Thm.INST substitution theorem
                val obligations = HOLset.addList (Term.empty_tmset,
                  List.map (Term.subst substitution) (HOLset.listItems live))
              in close obligations theorem end
        end
      (* Nonreflexive obligations still need checked replay below;
         the final hypothesis guard remains in force. *)
    in close (!obligations) theorem end

  val seq_hyp_rewrites = SmtSharedSimp.rules
    (simpLib.++ (pureSimps.pure_ss, simpLib.rewrites [listTheory.APPEND]))

  fun sequence_hyp_canon term =
    let
      val normalize =
        case SmtSharedSimp.normal_form seq_hyp_rewrites [] term of
          SOME theorem => theorem
        | NONE => Thm.REFL term
    in
      Thm.TRANS normalize
        (Conv.QCONV SmtReplayCanon.cpc_canon_conv
          (boolSyntax.rhs (Thm.concl normalize)))
    end

  fun discharge_later_checked_steps state allowed bag_echo theorem =
    let
      val extra = HOLset.difference (Thm.hypset theorem, allowed)
      val trace = cpc_trace_on ()
      val checked_count = ref 0
      fun trace_checked message =
        if trace then
          (Feedback.HOL_MESG ("CPC checked closure: " ^ message ());
           TextIO.flushOut TextIO.stdOut)
        else ()
      fun shallow_shape depth term =
        let
          fun head_name head =
            if Term.is_const head then
              let val {Thy, Name, ...} = Term.dest_thy_const head
              in Thy ^ "$" ^ Name end
            else if Term.is_var head then "variable"
            else if Term.is_abs head then "abstraction"
            else "application"
          fun take 0 _ = []
            | take _ [] = []
            | take n (first :: rest) = first :: take (n - 1) rest
        in
          if depth = 0 orelse not (Term.is_comb term) then
            head_name term
          else
            let val (head, arguments) = boolSyntax.strip_comb term
            in
              head_name head ^ "(" ^
              String.concatWith ","
                (List.map (shallow_shape (depth - 1))
                  (take 4 arguments)) ^ ")"
            end
        end
      val _ = trace_checked (fn () =>
        "hypotheses=" ^ Int.toString (HOLset.numItems extra))
      fun is_sequence_equation term =
        boolSyntax.is_eq term andalso
        listSyntax.is_list_type (Term.type_of (boolSyntax.lhs term))
      (* The solver can echo a source list constructor as a unit followed
         by a concatenation.  Try matching these proved normal forms before
         asking the general theory provers to derive the hypothesis. *)
      val sequence_context = Susp.delay (fn () =>
        index_hypotheses (HOLset.numItems extra > 1)
          (List.filter is_sequence_equation (HOLset.listItems allowed))
          (Conv.CONV_RULE sequence_hyp_canon o Thm.ASSUME))
      fun opaque_function_echo hypothesis =
        let
          val atom = if boolSyntax.is_neg hypothesis
            then boolSyntax.dest_neg hypothesis else hypothesis
        in
          SmtStepProve.is_opaque_application atom andalso
          List.exists (Lib.can Type.dom_rng o Term.type_of)
            (#2 (boolSyntax.strip_comb atom))
        end
      val limited = ref Term.empty_tmset
      val contextual = ref (Redblackmap.mkDict Term.compare)
      fun defer_combination hypothesis combine =
        (contextual := Redblackmap.insert (!contextual, hypothesis, combine);
         raise ERR "discharge_later_checked_steps"
           "contextual arithmetic can follow source hypothesis matching")
      fun prove_exact_hyp proof result =
        let
          val conclusion = Thm.concl proof
          val hypotheses = Thm.hyp result
          val hypothesis =
            case List.find (fn candidate =>
                Portable.pointer_eq (candidate, conclusion)) hypotheses of
              SOME candidate => candidate
            | NONE =>
                (case List.find (Term.aconv conclusion) hypotheses of
                   SOME candidate => candidate
                 | NONE => raise ERR "discharge_later_checked_steps"
                     "proved hypothesis is absent from the target theorem")
          val proof =
            if Portable.pointer_eq (Thm.concl proof, hypothesis) then proof
            else
              Thm.EQ_MP
                (SmtSkeletonProve.nodewise_equality
                  (Thm.concl proof) hypothesis)
                proof
        in Thm.MP (Thm.DISCH hypothesis result) proof end
      (* A hypothesis that this pass cannot prove is left to the extra
         hypothesis removal, so nothing here runs without its budget. *)
      fun replay_checked word_circuit hypothesis =
        let
          val proof = SmtResource.scoped_rung (fn error => raise error)
            (fn () =>
              replay_trust_admitted_mode_using word_circuit
                (SOME (allowed, defer_combination hypothesis)) false
                (SmtDatatypeProve.default_admission ())
                false false state [] hypothesis)
            SmtResource.Budgeted
          val _ = HOLset.member (Thm.hypset proof, hypothesis) andalso
            raise ERR "discharge_later_checked_steps"
              "checked trust replay deferred the hypothesis again"
        in proof end
      fun record_import_limit hypothesis replay =
        let
          fun record error =
            (limited := HOLset.add (!limited,hypothesis); raise error)
        in
          SmtResource.scoped_rung record
            (fn () => steering_fp_word_circuit replay) SmtResource.Budgeted
        end
      fun discharge (hypothesis, result) =
        with_entailment_time "discharge_later_checked_steps" (fn () =>
        let
          val _ = trace_checked (fn () =>
            (checked_count := !checked_count + 1;
             "begin=" ^ Int.toString (!checked_count) ^ " nodes=" ^
             Int.toString (SmtResource.dag_nodes_up_to 1025 hypothesis)))
          val _ = trace_checked (fn () =>
            "shape=" ^ shallow_shape 3 hypothesis)
          fun replay () =
            replay_checked (record_import_limit hypothesis) hypothesis
          fun from_context_or_replay () =
            let
              fun remaining () =
                if is_sequence_equation hypothesis then
                  SmtResource.or_else
                    (fn () => Susp.force sequence_context
                                (sequence_hyp_canon hypothesis))
                    replay
                else replay ()
            in
              (* Match count echoes before searching contextual consequences
                 of opaque higher-order applications. *)
              case bag_echo of
                SOME prove =>
                  if opaque_function_echo hypothesis then
                    SmtResource.or_else (fn () => prove hypothesis) remaining
                  else remaining ()
              | NONE => remaining ()
            end
          fun checked_proof () =
            let
              val large =
                SmtResource.dag_nodes_up_to 257 hypothesis > 256 orelse
                not (Option.isSome
                  (SmtReplayImport.bounded_raw_size 256 hypothesis))
            in if large then
              from_context_or_replay ()
            else
              SmtResource.or_else (fn () => cached_thm state hypothesis)
                from_context_or_replay
            end
          fun checked_generalization () =
            let
              val (variables, body) = boolSyntax.strip_forall hypothesis
              val _ = List.null variables andalso
                raise ERR "discharge_later_checked_steps"
                  "hypothesis is not universally closed"
              val body_proof = cached_thm state body
            in List.foldr
              (fn (variable, theorem) => Thm.GEN variable theorem)
              body_proof variables
            end
          fun checked_then_generalized () =
            SmtResource.or_else
              checked_proof
              checked_generalization
          val proof =
            if boolSyntax.is_forall hypothesis then
              (SmtResource.or_else
                 checked_generalization
                 checked_then_generalized)
            else checked_then_generalized ()
          val discharged = prove_exact_hyp proof result
          val _ = trace_checked (fn () =>
            "done=" ^ Int.toString (!checked_count))
        in discharged end) ()
        (* A hypothesis this pass cannot prove within its budget stays
           deferred for remove_extra_hyps. *)
        handle Feedback.HOL_ERR holerr =>
                 (trace_checked (fn () =>
                    "deferred: " ^ Feedback.message_of holerr);
                  result)
      (* Give the ordinary context bridges their original chance to prove
         this obligation before enlarging the retained word import. *)
      fun retry_word hypothesis result =
        if HOLset.member (!limited,hypothesis) then
          (SmtResource.try_within_cpu_time
            SmtResource.max_hypothesis_entailment_time (fn () =>
              let
                fun unbounded replay =
                  SmtResource.scoped_rung (fn error => raise error)
                    (fn () => retry_fp_word_circuit replay)
                    SmtResource.Unbudgeted
                val proof = replay_checked unbounded hypothesis
              in prove_exact_hyp proof result end) ()
           handle Feedback.HOL_ERR _ => NONE)
        else NONE
      fun retry hypothesis result =
        case Redblackmap.peek (!contextual, hypothesis) of
          NONE => retry_word hypothesis result
        | SOME combine =>
            (case SmtResource.try_within_cpu_time
                    SmtResource.max_hypothesis_entailment_time
                    (fn () => prove_exact_hyp (combine ()) result) () of
               SOME proof => SOME proof
             | NONE => retry_word hypothesis result)
            handle Feedback.HOL_ERR _ => retry_word hypothesis result
      val discharged = HOLset.foldl discharge theorem extra
    in
      (discharged,
       if HOLset.isEmpty (!limited) andalso
          Redblackmap.numItems (!contextual) = 0 then no_fp_word_import_retry
       else retry)
    end

  (* The legacy receiver needs the same dynamic isolation as graph workers.
     In particular a nested replay must not erase its caller's FP/literal
     laws, and neither a normal exit nor an exception may retain this replay. *)
  fun with_replay_memos action input =
    let
      val facts = !(fp_canonical_fact_laws ())
      val lowerings = !(fp_atom_lowerings ())
      val booleans = !(fp_boolean_atom_normalizations ())
      val bridges = !(fp_atom_bridge_laws ())
      val checks = !(fp_source_checks ())
      val constructors = !(constructor_laws ())
      val graph_nodes = !(graph_node_normalizer ())
      fun restore () =
        (fp_canonical_fact_laws () := facts;
         fp_atom_lowerings () := lowerings;
         fp_boolean_atom_normalizations () := booleans;
         fp_source_checks () := checks;
         fp_atom_bridge_laws () := bridges;
         constructor_laws () := constructors;
         graph_node_normalizer () := graph_nodes)
      (* Word schemas are shared within this replay only. *)
      fun run () = SmtWordGraph.with_shared_schemas
        (fn input => (reset_replay_memos (); action input)) input
    in
      (run () before restore ())
      handle error => (restore (); raise error)
    end

  local
    fun trace_proof_closure enabled message =
      if enabled then
        (Feedback.HOL_MESG ("CPC proof closure: " ^ message);
         TextIO.flushOut TextIO.stdOut)
      else ()

    fun finish_checked_proof bag_arrays trace
        (asl, g, allowed, state : state, thm) =
    let
      fun trace_check message = trace_proof_closure trace message
      (* Command replay has finished. Its optional normalization hints must
         not retain that phase's intermediates during native closure. The
         checked theorem dependencies and source context remain; this replay's
         enclosing boundary still restores every caller-owned memo on exit. *)
      val _ = if trace then
        trace_check ("release command hints: fp=" ^
          Int.toString (Redblackmap.numItems (!(fp_atom_lowerings ()))) ^ "/" ^
          Int.toString
            (Redblackmap.numItems (!(fp_boolean_atom_normalizations ()))))
        else ()
      val _ = reset_replay_memos ()
      val thm = SmtResource.replay_step "CPC FP private abbreviations"
        (profile "CPC(check:fp_private_abbreviations)"
          instantiate_cpc_fp_private_markers) thm
      val _ = trace_check "private markers instantiated"
      val thm = SmtResource.replay_step "CPC FP private markers"
        (profile "CPC(check:fp_private_unbound)"
          (instantiate_cpc_fp_unbound_markers state allowed)) thm
      val _ = trace_check "unbound private markers reconstructed"
      val thm = SmtResource.replay_step "CPC private constants"
        (profile "CPC(check:private_constants)"
          (instantiate_cpc_private_constants state allowed)) thm
      (* The checked pass may defer to one of the source-context bridges.
         Retry their complete obligation only when none can discharge it. *)
      (* Parsed compact assumptions may be stated in ordinary syntax by the
         caller. Transport each matched hypothesis before general discharge. *)
      val thm =
        let
          val context = boolSyntax.mk_neg g :: asl
          val extra = HOLset.listItems (HOLset.difference
            (Thm.hypset thm, allowed))
          fun discharge (hypothesis, result) =
            if CPC_ProofParser.contains_compact hypothesis then
              let
                fun prove source = Thm.EQ_MP
                  (CPC_ProofParser.align_cpc_binders source hypothesis)
                  (Thm.ASSUME source)
              in
                case Lib.total (Lib.tryfind prove) context of
                  SOME theorem => Drule.PROVE_HYP theorem result
                | NONE => result
              end
            else result
        in List.foldl discharge thm extra end
      fun discharge thm =
        let
          val bag_echo =
            if bag_arrays then
              let val extra = HOLset.difference (Thm.hypset thm, allowed) in
                SOME (array_bag_echoes (HOLset.numItems extra > 1)
                  (boolSyntax.mk_neg g :: asl))
              end
            else NONE
          val (thm, retry) = profile "CPC(check:discharge_later_checked_steps)"
            (discharge_later_checked_steps state allowed bag_echo) thm
          val _ = trace_check "checked hypotheses discharged"
        in
          profile "CPC(check:remove_extra_hyps)"
            (remove_extra_hyps retry) (asl, g, thm)
        end
      val thm = SmtResource.replay_step "CPC remove_extra_hyps" discharge thm
      val _ = trace_check "extra hypotheses removed"
      val _ = profile "CPC(check:hypotheses)" HOLset.isSubset
        (Thm.hypset thm, allowed) orelse
        raise ERR "check_proof"
          ("CPC proof retains unexpected hypotheses: " ^
           String.concatWith ", " (List.map Library.term_to_string
             (HOLset.listItems (HOLset.difference (Thm.hypset thm, allowed)))) ^
           "; allowed: " ^ String.concatWith ", "
             (List.map Library.term_to_string (HOLset.listItems allowed)))
    in
      thm
    end
  in
    fun check_proof_impl definitions bag_arrays args =
      with_replay_memos
        (fn (asl, g, proof : proof) => let
        val trace = cpc_trace_on ()
        val initial = initial_state definitions asl
        val initial = {asserted_hyps = #asserted_hyps initial,
          scope_hyps = [],private_const_hyps = SOME (ref Term.empty_tmset),
          translation_definitions = definitions,steps = #steps initial,
          thm_cache = #thm_cache initial,cache_stats = #cache_stats initial}
        val (state, thm) = replay_commands initial (proof_commands proof)
        val _ = trace_proof_closure trace "replay complete"
        val _ = profile_cardinalities state
        val _ = profile "CPC(check:conclusion)"
          (fn (left, right) => Term.aconv left right)
          (Thm.concl thm, boolSyntax.F) orelse
          raise ERR "check_proof" "final CPC conclusion is not F"
        val allowed = HOLset.addList (Term.empty_tmset,
          boolSyntax.mk_neg g :: asl)
        (* Exclude allocated markers from original Sources before either
           kind of private abbreviation is instantiated. *)
        val _ = validate_cpc_fp_private_sources allowed
        (* Native closure does not query command IDs. Keep every checked
           cached theorem and its original context, but retire completed
           command/provenance records. Tail-call closure so this frame does
           not keep the command state alive during large native proofs. *)
        val closure : state = {
          asserted_hyps = #asserted_hyps state,
          scope_hyps = #scope_hyps state,
          private_const_hyps = #private_const_hyps state,
          translation_definitions = #translation_definitions state,
          steps = Redblackmap.mkDict String.compare,
          thm_cache = #thm_cache state,
          cache_stats = #cache_stats state
        }
      in
        finish_checked_proof bag_arrays trace (asl, g, allowed, closure, thm)
      end) args
  end

  (* The memos over the terms of one proof. *)
  fun clear_proof_memos () =
    (term_shapes := new_term_shapes ();
     operator_templates := new_operator_templates ();
     term_dictionary := theory_dictionary)

  fun check_proof dictionary definitions bag_arrays
      (args as (_, _, proof)) =
    (term_dictionary := dictionary;
     Portable.finally clear_proof_memos
       (fn () => #with_context proof (fn () =>
         profile "CPC(check_proof:total)"
           (check_proof_impl definitions bag_arrays) args)) ())

  fun check_proof_with_definitions definitions =
    check_proof theory_dictionary definitions false

  (* [dicts] must be the dictionaries that parsed the proof: they hold the
     lambdas of the partial applications that it names. *)
  fun check_proof_for_translation (translation : SmtLib.translation) dicts =
    check_proof (proof_dictionary (fn () => dicts))
      (SmtLib.translation_definitions translation)
      (Option.isSome (#bag_array_sorts translation))

end

end
