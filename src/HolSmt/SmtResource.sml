(* Copyright (c) 2026 The HOL4 contributors. *)

(* Fixed resource budgets for checked theory replay. *)

structure SmtResource =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtResource"

  (* A size or time limit that ends one of several methods tried in turn:
     its breach is an ordinary HOL_ERR, which a caller with a next method
     recognises by is_limit. *)
  val limit_prefix = "limit exceeded: "

  fun raise_limit function_name message =
    raise ERR function_name (limit_prefix ^ message)

  fun is_limit holerr =
    Feedback.top_structure_of holerr = "SmtResource" andalso
    String.isPrefix limit_prefix (Feedback.message_of holerr)

  fun check_limit function_name limit observed =
    if observed <= limit then ()
    else raise_limit function_name
      ("more than " ^ Int.toString limit ^ " nodes")

  (* [measure] is term_nodes_up_to (tree) or dag_nodes_up_to (DAG). *)
  fun check_nodes function_name measure limit term =
    check_limit function_name limit (measure limit term)

  val max_fp_arithmetic_circuit_width = 32
  val max_bitblast_step_time = Time.fromSeconds 10
  val max_bitblast_term_nodes = 200000
  (* TASK_17 measurement, commit 1f0a12403, Poly/ML 5.9.2: the authentic
     word8 COND_BBLAST bridge clause has 1,695,351 tree nodes and completed
     in 40.158 s (the prior independent measurement was 40.318 s).  Small
     word8 word_decide/rewrite/BV-th-lemma cases took 0.038/0.083/0.006 s.
     Two million nodes admits that legitimate clause; 90 seconds gives more
     than 2x time headroom.  TASK_15's owned-fragment precondition is the
     primary defense; these limits are the heap-pressure backstop. *)
  val max_bv_replay_step_time = Time.fromSeconds 90
  val max_bv_replay_term_nodes = 2000000
  (* This replay class is measured as a DAG, not an unfolded tree.  The
     authentic word32 midpoint proof contains a 4,332-node shared skeleton;
     8,192 is the next fixed power-of-two capacity.  Each admitted attempt
     still has its independent 30-second kernel-replay boundary. *)
  val max_skeleton_replay_step_time = Time.fromSeconds 30
  val max_skeleton_replay_dag_nodes = 8192
  (* Discharging a deferred proof hypothesis runs a general first-order
     search, so bound it: an undischargeable hypothesis must fail with a
     diagnostic rather than hang the replay. *)
  val max_hypothesis_entailment_time = Time.fromSeconds 10

  (* Run [first]; if it raises a HOL_ERR run [second].  Any other exception
     escapes unchanged. *)
  fun or_else first second =
    first () handle Feedback.HOL_ERR _ => second ()

  (* A successful fallback still wins. Keep a resource error if it fails. *)
  fun or_else_preserving_limit first second =
    first () handle original as Feedback.HOL_ERR error =>
      if is_limit error then
        (second () handle Feedback.HOL_ERR _ => raise original)
      else second ()

  fun terminal_diagnostic_exception exn =
    case exn of
      Interrupt => true
    | Timeout.TIMEOUT _ => true
    | _ => false

  (* Diagnostic work is secondary to the proof action.  A terminal primary
     exception keeps precedence; otherwise a terminal secondary exception
     remains visible.  The final continuation either preserves a nonterminal
     primary exception or discards a nonterminal diagnostic failure. *)
  fun resolve_diagnostic_exception original diagnostic nonterminal =
    if terminal_diagnostic_exception original then
      (ignore (Exn.capture diagnostic ()); raise original)
    else
      case Exn.capture diagnostic () of
        Exn.Res _ => nonterminal original
      | Exn.Exn exn =>
          if terminal_diagnostic_exception exn then raise exn
          else nonterminal original

  fun bounded_text maximum text =
    if String.size text <= maximum then text
    else if maximum <= 0 then ""
    else if maximum <= 3 then String.substring (text, 0, maximum)
    else String.substring (text, 0, maximum - 3) ^ "..."

  fun max_step_time_for category =
    if category = "BitVector" then max_bv_replay_step_time
    else if category = "Skeleton" then max_skeleton_replay_step_time
    else max_bitblast_step_time

  (* Pointer-cache indexing must distinguish broad, homogeneous application
     DAGs without unfolding their trees.  Two bounded operand paths reach
     beyond the identical operator prefixes of curried applications.  This
     is only an index hint: every hit is resolved by exact pointer equality.
     Tables store the code. Private bucket arrays use its reduction. *)
  val pointer_depth = 16
  val pointer_code = SmtReplayImport.pointer_code pointer_depth
  val pointer_bucket = SmtReplayImport.pointer_bucket pointer_depth

  (* Repeated primitive types should not migrate to the cold end of a
     type-admission cache as independently allocated types are discovered.
     Move a physical hit to the front; retain every entry and use no
     structural equality or context-dependent classifier as a cache key. *)
  fun recent_pointer_lookup cache key =
    let
      val current = !cache
      fun seek _ [] = NONE
        | seek skipped ((entry as (saved, value)) :: rest) =
            if Portable.pointer_eq (key, saved) then
              (if skipped = 0 then ()
               else cache := entry :: (List.take (current, skipped) @ rest);
               SOME value)
            else seek (skipped + 1) rest
    in seek 0 current end

  local
    exception Exceeded
    exception TreeComplete of int
  in
  (* Preserve the binder-inclusive unfolded-tree metric, but compute each
     shared compound node's size once.  Summaries saturate at limit + 1;
     neither sharing nor memoization changes admission.  Keep the raw-size
     preflight before opening an outermost binder, since dest_abs may
     normalize its entire body; a binder inside it is smaller.  An
     ordinary tree visitor advances at every lookup and pointer
     comparison, so collision-heavy or unshared inputs can finish
     without waiting for the memoized traversal.  Cache hints only index
     exact physical-identity checks. *)
  fun term_nodes_up_to limit root =
    if limit < 1 then 1
    else
    (let
      (* A pending term is paired with whether it lies under a binder whose
         raw size was checked.  A binder there needs no check of its own:
         its body is already within the budget, and if it is over what is
         left, the walk exceeds the limit inside it all the same. *)
      val tree_pending = ref [(root, false)]
      val tree_count = ref 0
      fun tree_step () =
        case !tree_pending of
          [] => raise TreeComplete (!tree_count)
        | (term, fits) :: rest =>
            let
              val count = !tree_count + 1
              val _ = if count <= limit then () else raise Exceeded
              val pending =
                if Term.is_comb term then
                  let val (left, right) = Term.dest_comb term
                  in (left, fits) :: (right, fits) :: rest end
                else if Term.is_abs term then
                  if fits orelse Option.isSome
                       (SmtReplayImport.bounded_raw_size
                          (limit - count + 1) term)
                  then
                    let val (binder, body) = Term.dest_abs term
                    in (binder, true) :: (body, true) :: rest end
                  else raise Exceeded
                else rest
            in tree_pending := pending; tree_count := count end
      (* Small clauses usually finish before the DAG cache is needed.
         For large terms keep the same bounded collision fallback, with
         the tree visitor resuming where this prefix ends. *)
      fun start 0 = ()
        | start remaining = (tree_step (); start (remaining - 1))
      val _ = start 64
      datatype action = Visit of Term.term * bool
        | Finish of Term.term * int * Term.term * Term.term
      val maximum_buckets = 4093
      val buckets = ref (Array.array
        (32, [] : (Term.term * int * int) list))
      val entries = ref 0
      val observed = ref 0
      val hint = pointer_bucket maximum_buckets
      fun find term code =
        (tree_step ();
         case List.find
            (fn (prior, _, _) =>
              (tree_step (); Portable.pointer_eq (term, prior)))
            (Array.sub (!buckets, code mod Array.length (!buckets))) of
          SOME (_, _, size) => SOME size
        | NONE => NONE)
      fun save term code size =
        let
          val current = !buckets
          val capacity = Array.length current
          val grown =
            if capacity < maximum_buckets andalso
               !entries >= 2 * capacity then
              let
                val target = Array.array
                  (Int.min (maximum_buckets, 2 * capacity), [])
                fun reindex (entry as (_, code, _)) =
                  let val slot = code mod Array.length target in
                    Array.update (target, slot,
                      entry :: Array.sub (target, slot))
                  end
                val _ = Array.app (List.app reindex) current
              in target end
            else current
          val slot = code mod Array.length grown
          val _ = Array.update (grown, slot,
            (term, code, size) :: Array.sub (grown, slot))
        in buckets := grown; entries := !entries + 1 end
      fun compound term = Term.is_comb term orelse Term.is_abs term
      fun completed term =
        if not (compound term) then 1
        else case find term (hint term) of
          SOME size => size
        | NONE => raise ERR "term_nodes_up_to" "incomplete size traversal"
      fun loop [] = completed root
        | loop (Visit (term, under) :: pending) =
            if not (compound term) then loop pending
            else
              let val code = hint term in
                case find term code of
                  SOME _ => loop pending
                | NONE =>
                    let
                      val _ = observed := !observed + 1
                      val _ = if !observed <= limit then ()
                        else raise Exceeded
                      val opens = Term.is_abs term
                      val (left, right) =
                        if not opens then Term.dest_comb term
                        else if under orelse Option.isSome
                          (SmtReplayImport.bounded_raw_size limit term)
                        then Term.dest_abs term
                        else raise Exceeded
                      val under = under orelse opens
                    in loop (Visit (left, under) :: Visit (right, under) ::
                      Finish (term, code, left, right) :: pending) end
              end
        | loop (Finish (term, code, left, right) :: pending) =
            let
              val left_size = completed left
              val right_size = completed right
              val _ = if left_size < limit andalso
                         right_size <= limit - left_size - 1 then ()
                else raise Exceeded
              val _ = save term code (1 + left_size + right_size)
            in loop pending end
    in loop [Visit (root, false)] end
    handle Exceeded => limit + 1 | TreeComplete size => size)
  end

  (* Unmetered, owner-local metadata only: exact keys stay in red-black trees
     so collisions retain logarithmic bounds. Splitting private mutable roots
     avoids copying a large persistent path for each insertion. Callers must
     supply an equality-preserving constant-work hash and retain their own
     admission/lifetime policy. No Work or theorem admission comes from this
     index. Empty backing blocks are allocated only when first written. *)
  fun new_key_map compare hash =
    let
      val count = 4093
      val block_size = 32
      val empty = Redblackmap.mkDict compare
      val blocks = Array.array ((count+block_size-1) div block_size,NONE)
      fun bucket key = Word.toInt (Word.mod (hash key,Word.fromInt count))
      fun peek key =
        let val slot = bucket key in
          case Array.sub (blocks,slot div block_size) of NONE => NONE
          | SOME block =>
              Redblackmap.peek (Array.sub (block,slot mod block_size),key)
        end
      fun insert (key,value) =
        let
          val slot = bucket key
          val index = slot div block_size
          val offset = slot mod block_size
          val block = case Array.sub (blocks,index) of SOME block => block
            | NONE =>
                let val block = Array.array
                      (Int.min (block_size,count-index*block_size),empty)
                in Array.update (blocks,index,SOME block);block end
        in Array.update (block,offset,Redblackmap.insert
          (Array.sub (block,offset),key,value)) end
    in {peek=peek,insert=insert} end

  fun integer_pair_hash (left,right) =
    Word.+ (Word.* (Word.fromInt left,0w37),Word.fromInt right)

  (* Exact structural keys for bounded replay caches.  Compound keys compare
     canonical child IDs instead of repeatedly comparing entire term DAGs.
     Types and declaration identities are part of leaf keys; abstractions
     retain the public kernel's alpha-equivalence boundary.  Exhaustion is a
     cache miss, not a replay refusal, and reservations bound pending work as
     well as retained physical nodes. *)
  fun new_bounded_term_index_with_types {admit_binder, intern_type} maximum =
    let
      datatype key = Variable of string * int
        | Constant of KernelSig.kernelid * int
        | Application of int * int
      fun compare (Variable fields, Variable fields') =
            Lib.pair_compare (String.compare, Int.compare) (fields, fields')
        | compare (Variable _, _) = LESS
        | compare (_, Variable _) = GREATER
        | compare (Constant fields, Constant fields') =
            Lib.pair_compare (KernelSig.id_compare, Int.compare)
              (fields, fields')
        | compare (Constant _, _) = LESS
        | compare (_, Constant _) = GREATER
        | compare (Application fields, Application fields') =
            Lib.pair_compare (Int.compare, Int.compare) (fields, fields')
      fun hash (Variable (_,ty)) = Word.fromInt ty
        | hash (Constant (id,ty)) =
            integer_pair_hash (KernelSig.epoch_of id,ty)
        | hash (Application children) = integer_pair_hash children
      val nodes = new_key_map compare hash
      val abstractions = ref (Redblackmap.mkDict Term.compare)
      val types = ref (Redblackmap.mkDict Type.compare)
      val next = ref 0
      val reserved = ref 0
      val physical = SmtPointerTable.new
        {hint = pointer_code, initial = 1, plateau = Array.maxLen}
      fun type_id ty = case intern_type of
          SOME intern => intern ty
        | NONE =>
            (case Redblackmap.peek (!types, ty) of
               SOME id => id
             | NONE =>
                 let val id = Redblackmap.numItems (!types)
                 in types := Redblackmap.insert (!types, ty, id); id end)
      fun fresh () = let val id = !next in next := id + 1; id end
      fun intern key =
        case #peek nodes key of
          SOME id => id
        | NONE =>
            let val id = fresh ()
            in #insert nodes (key,id); id end
      (* Fresh copies of small terms share an exact structural key but
         all collide in the physical table. Recompute those keys instead
         of retaining every copy. Three application levels bound the work
         by 15 nodes, even for a shared tree. Keep every requested root,
         binder, and larger subgraph available for physical lookup. *)
      fun small depth term =
        if Term.is_comb term then depth > 0 andalso
          small (depth-1) (Term.rator term) andalso
          small (depth-1) (Term.rand term)
        else not (Term.is_abs term)
      fun visit root term =
          case SmtPointerTable.probe physical term of
            SmtPointerTable.Bound id => SOME id
          | SmtPointerTable.Unbound place =>
              if !reserved >= maximum then NONE
              else
                let
                  val _ = reserved := !reserved + 1
                  val start = !next
                  val result =
                    if Term.is_var term then SOME (intern
                      (Variable (#1 (Term.dest_var term),
                        type_id (Term.type_of term))))
                    else if Term.is_const term then
                      let val {Name, Ty, ...} = Term.dest_thy_constid term in
                        SOME (intern (Constant (Name, type_id Ty)))
                      end
                    else if Term.is_comb term then
                      let val (left, right) = Term.dest_comb term in
                        case (visit false left, visit false right) of
                          (SOME left_id, SOME right_id) =>
                            SOME (intern (Application (left_id, right_id)))
                        | _ => NONE
                      end
                    else if not (admit_binder term) then NONE
                    else
                      (case Redblackmap.peek (!abstractions, term) of
                         SOME id => SOME id
                       | NONE =>
                           let val id = fresh () in
                             abstractions := Redblackmap.insert
                               (!abstractions, term, id);
                             SOME id
                           end)
                  val _ = case result of
                      NONE => ()
                    | SOME id =>
                        if not root andalso id < start andalso small 3 term
                        then
                          reserved := !reserved - 1
                        else SmtPointerTable.settle physical place term id
                in result end
    in visit true end

  (* Existing term clients retain their original abstraction/Type policy. *)
  fun new_bounded_term_index maximum =
    new_bounded_term_index_with_types
      {admit_binder = fn _ => true, intern_type = NONE} maximum

  (* Replay terms are DAGs.  Count each node once while retaining the
     saturated unfolded-tree metric used by the skeleton profiler.  Keeping
     this measurement here gives admission gates and the skeleton engine one
     structural cost model instead of two subtly different traversals. *)
  val max_metric =
    case Int.maxInt of
      SOME maximum => maximum
    | NONE => 1073741823

  fun saturated_add left right =
    if left >= max_metric - right then max_metric else left + right

  (* Opening a binder rebuilds its body, which loses the body's sharing:
     a binder whose body is over max_bv_replay_term_nodes as a tree is not
     opened, and the walk fails with a limit error. *)
  val boundary = 100

  (* The caller threads its count through the ordinary walk. Probe at the
     first checkpoint and at successive doublings of that count. *)
  fun doubling_checkpoints {first} action =
    let val next = ref first
    in {next = next, passed = fn count => (next := 2 * !next; action count)}
    end

  local
    exception SearchLimit
    exception Answer of bool

    fun search_shared predicate budget root =
      let
        val table = SmtPointerTable.new
          {hint = SmtReplayImport.pointer_code 16, initial = 7, plateau = 4093}
        val spent = ref 0
        fun spend cost =
          (spent := !spent + cost;
           if !spent > budget then raise SearchLimit else ())
        fun atom tm = Term.is_var tm orelse Term.is_const tm
        fun duplicate term =
          let
            val (seen, compares) =
              SmtPointerTable.lookup_counted table (budget - !spent) term
            val _ = spend compares
          in
            case seen of
              SOME () => true
            | NONE =>
                if !spent = budget then raise SearchLimit
                else (SmtPointerTable.insert table term (); false)
          end
        (* Leaves and applications of two atoms cost less to revisit than
           to record. Their predicate calls still count towards the budget. *)
        fun visit [] = false
          | visit (term :: rest) =
              (spend 1;
               if Term.is_comb term then
                 let val (operator, operand) = Term.dest_comb term in
                   if not (atom operator andalso atom operand) andalso
                      duplicate term then visit rest
                   else
                     predicate term orelse visit (operator :: operand :: rest)
                 end
               else if Term.is_abs term then
                 if duplicate term then visit rest
                 else predicate term orelse visit (Term.body term :: rest)
               else predicate term orelse visit rest)
      in SOME (visit [root]) handle SearchLimit => NONE end
  in
    (* Like find_term, test the node before its body or operands. After
       a long prefix, try a memoized walk charged to the work already
       done. Predicates are pure, so skipping a repeated object is safe.
       This checkpoint leaves the 3001-visit linear case on the plain
       walk and the shared conditional chain can finish below 100k visits. *)
    fun exists_subterm predicate root =
      let
        val {next, passed} = doubling_checkpoints {first = 3072}
          (fn count =>
            case search_shared predicate (count div boundary) root of
              SOME answer => raise Answer answer
            | NONE => ())
        fun visit (term, count) =
          (if count >= !next then passed count else ();
           if predicate term then ~1
           else if Term.is_abs term then visit (Term.body term, count + 1)
           else if Term.is_comb term then
             let
               val (operator, operand) = Term.dest_comb term
               val after = visit (operator, count + 1)
             in if after < 0 then after else visit (operand, after) end
           else count + 1)
      in visit (root, 0) < 0 handle Answer answer => answer end
  end

  fun term_children term =
    if Term.is_comb term then
      let val (operator, operand) = Term.dest_comb term
      in [operator, operand] end
    else if Term.is_abs term then
      (case SmtReplayImport.bounded_raw_size max_bv_replay_term_nodes term of
         NONE => raise_limit "term_children"
           ("binder body of more than " ^
            Int.toString max_bv_replay_term_nodes ^ " nodes as a tree")
       | SOME _ => [#2 (Term.dest_abs term)])
    else []

  (* term_children for a walk that is [under] a binder term_children opened.
     A binder there needs no check of its own: its raw size is less than
     the outer binder's. *)
  fun term_children_under under term =
    if under andalso Term.is_abs term then [#2 (Term.dest_abs term)]
    else term_children term

  type bounded_structure = {
    dag_nodes : int,
    edges : int,
    max_binder_depth : int,
    max_identifier_bytes : int,
    complete : bool
  }

  (* A compact scan of the pointer-distinct nodes of [root], while [within]
     holds of the node count.  Edges count children of each admitted DAG
     node once; identifier sizes come only from variable and constant
     metadata and never render a term.  A node enters the seen table when
     it is left, so a lookup never compares with the nodes on the current
     path (in an acyclic graph a node met again has been left): an
     unshared chain, whose nodes the hint cannot tell apart, costs its
     length. *)
  local
  fun scan metrics children_at inspect within root : bounded_structure =
    let
      (* Descend directly into the first child. Keep only the parent
         and the remaining children on an explicit stack, reusing the
         list provided by children_at. *)
      datatype frame = Done
        | Resume of Term.term * (Term.term, unit) SmtPointerTable.place *
                    int * Term.term list * frame
      val seen = SmtPointerTable.new
        {hint = pointer_code, initial = 1, plateau = Array.maxLen}
      fun identifier_bytes term =
        if Term.is_var term then String.size (#1 (Term.dest_var term))
        else if Term.is_const term then
          String.size (#Name (Term.dest_thy_const term))
        else 0
      fun resume (Done, nodes, edges, depth, identifier) =
            {dag_nodes = nodes, edges = edges, max_binder_depth = depth,
             max_identifier_bytes = identifier, complete = true}
        | resume (Resume (term, place, _, [], pending),
                  nodes, edges, depth, identifier) =
            (SmtPointerTable.settle seen place term ();
             resume (pending, nodes, edges, depth, identifier))
        | resume (Resume (term, place, level, child :: rest, pending),
                  nodes, edges, depth, identifier) =
            enter (child, level, Resume (term, place, level, rest, pending),
                   nodes, edges, depth, identifier)
      and enter (term, level, pending, nodes, edges, depth, identifier) =
        case SmtPointerTable.probe seen term of
          SmtPointerTable.Bound () =>
            resume (pending, nodes, edges, depth, identifier)
        | SmtPointerTable.Unbound place =>
          let
            val _ = inspect term
            val nodes = nodes + 1
            val children = children_at level term
            val edges = if metrics then
                saturated_add edges (List.length children) else edges
            val depth = if metrics then Int.max (depth, level) else depth
            val identifier = if metrics then
                Int.max (identifier, identifier_bytes term) else identifier
          in
            if not (within nodes) then
              {dag_nodes = nodes, edges = edges, max_binder_depth = depth,
               max_identifier_bytes = identifier, complete = false}
            else case children of
              [] =>
                (SmtPointerTable.settle seen place term ();
                 resume (pending, nodes, edges, depth, identifier))
            | child :: rest =>
                let val next = if Term.is_abs term then level + 1 else level
                    val stack = Resume (term, place, next, rest, pending)
                in enter (child, next, stack, nodes, edges, depth, identifier)
                end
          end
    in
      enter (root, 0, Done, 0, 0, 0, 0)
  end

  in
  fun structure_walk children inspect within root =
    scan true children inspect within root

  (* Visitors and node limits need neither identifier strings nor edge
     counts. Keep the same traversal order, binder guards and stop point. *)
  fun walk_dag children inspect within root =
    #dag_nodes (scan false children inspect within root)
  end

  fun dag_nodes_up_to_with_inspector inspect limit =
    walk_dag (fn depth => term_children_under (depth > 0)) inspect
      (fn nodes => nodes <= limit)

  fun dag_nodes_up_to limit = dag_nodes_up_to_with_inspector ignore limit

  (* The scan with a hard distinct-node bound. *)
  fun bounded_structure_with_children_at children_at inspect limit =
    structure_walk children_at inspect (fn nodes => nodes <= limit)

  fun bounded_structure_with_children children_of =
    bounded_structure_with_children_at (fn _ => children_of)

  val bounded_structure_with_inspector =
    bounded_structure_with_children_at
      (fn depth => term_children_under (depth > 0))

  fun bounded_structure limit root =
    bounded_structure_with_inspector (fn _ => ()) limit root

  (* [visit] each pointer-distinct subterm of [root] once, with no node
     bound.  A node that [prune] holds of is neither visited nor opened. *)
  fun app_dag_with_pruning prune visit root =
    let
      fun inspect node = if prune node then () else visit node
      fun children depth node =
        if prune node then [] else term_children_under (depth > 0) node
    in ignore (walk_dag children inspect (fn _ => true) root) end

  val app_dag = app_dag_with_pruning (fn _ => false)

  (* Whether [predicate] holds of a subterm of [root]; the walk of app_dag
     stops at the first witness. *)
  fun exists_dag predicate root =
    let exception Found in
      (app_dag (fn term => if predicate term then raise Found else ()) root;
       false)
      handle Found => true
    end

  (* Inspect each physical miss before any leaf Type comparison or binder
     opening. Ordinary callers retain the same metric through the no-op
     wrapper below; owned callers can fuse their conservative preflight. *)
  fun term_measure_with_inspector inspect term =
    let
      datatype key = Variable of string * int
        | Constant of KernelSig.kernelid * int
        | Application of int * int
      fun key_compare (Variable (name, ty), Variable (name', ty')) =
            Lib.pair_compare (String.compare, Int.compare)
              ((name, ty), (name', ty'))
        | key_compare (Variable _, _) = LESS
        | key_compare (_, Variable _) = GREATER
        | key_compare (Constant (id, ty), Constant (id', ty')) =
            Lib.pair_compare (KernelSig.id_compare, Int.compare)
              ((id, ty), (id', ty'))
        | key_compare (Constant _, _) = LESS
        | key_compare (_, Constant _) = GREATER
        | key_compare (Application children, Application children') =
            Lib.pair_compare (Int.compare, Int.compare) (children, children')
      fun hash (Variable (_,ty)) = Word.fromInt ty
        | hash (Constant (id,ty)) =
            integer_pair_hash (KernelSig.epoch_of id,ty)
        | hash (Application children) = integer_pair_hash children
      val nodes = new_key_map key_compare hash
      val abstractions = ref (Redblackmap.mkDict Term.compare)
      val types = ref (Redblackmap.mkDict Type.compare)
      val next = ref 0
      (* Select a smaller memo for short application trees. The inspector
         still runs before any type comparison or binder opening. *)
      fun fits [] _ = true
        | fits _ 0 = false
        | fits (node :: rest) remaining =
            if Term.is_comb node then
              let val (operator,operand) = Term.dest_comb node
              in fits (operator :: operand :: rest) (remaining - 1) end
            else not (Term.is_abs node) andalso fits rest (remaining - 1)
      val buckets = if fits [term] 16 then 127 else 4093
      val physical = Array.array (buckets, [] : (Term.term * (int * int)) list)
      fun type_id ty =
        case Redblackmap.peek (!types, ty) of
          SOME id => id
        | NONE =>
            let val id = Redblackmap.numItems (!types)
            in types := Redblackmap.insert (!types, ty, id); id end
      fun fresh size =
        let val id = !next in next := id + 1; (id, size) end
      fun intern key size =
        case #peek nodes key of
          SOME result => result
        | NONE =>
            let val result = fresh size
            in #insert nodes (key,result); result end
      fun visit term =
        let
          val bucket = pointer_bucket buckets term
        in
          case List.find (fn (saved, _) => Portable.pointer_eq (term, saved))
              (Array.sub (physical, bucket)) of
            SOME (_, result) => result
          | NONE =>
              let
                val _ = inspect term
                val result =
                  if Term.is_var term then intern
                    (Variable (#1 (Term.dest_var term),
                       type_id (Term.type_of term))) 1
                  else if Term.is_const term then
                    let val {Name, Ty, ...} = Term.dest_thy_constid term in
                      intern (Constant (Name, type_id Ty)) 1
                    end
                  else if Term.is_comb term then
                    let
                      val (left, right) = Term.dest_comb term
                      val (left_id, left_size) = visit left
                      val (right_id, right_size) = visit right
                    in intern (Application (left_id, right_id))
                      (saturated_add 1 (saturated_add left_size right_size)) end
                  else
                    (* Alpha-equivalence of abstractions is a public-kernel
                       boundary.  Retain the old structural key and bounded
                       opening here; all surrounding applications use IDs. *)
                    (case Redblackmap.peek (!abstractions, term) of
                       SOME result => result
                     | NONE =>
                         let val result = fresh (List.foldl
                           (fn (child, size) => saturated_add size
                             (#2 (visit child))) 1 (term_children term))
                         in abstractions := Redblackmap.insert
                           (!abstractions, term, result); result end)
                val _ = Array.update (physical, bucket,
                  (term, result) :: Array.sub (physical, bucket))
              in result end
        end
    in
      {tree_nodes = #2 (visit term), dag_nodes = !next}
    end

  val term_measure = term_measure_with_inspector (fn _ => ())

  fun tree_nodes term = #tree_nodes (term_measure term)

  fun dag_nodes term = #dag_nodes (term_measure term)

  (* A sequence of related terms often shares most of its applications.
     The union of their physical subterms is an upper bound on each DAG.
     Only settle completed subtrees, so an interrupted traversal cannot
     publish a partial bound. On overflow, or at a binder, use the normal
     single-root admission with its original binder checks. *)
  fun new_dag_fits limit =
    let
      val seen = SmtPointerTable.new
        {hint = pointer_code, initial = 1, plateau = Array.maxLen}
      exception Full
      exception Binder
      fun fits root =
        let
          val count = ref (SmtPointerTable.size seen)
          fun visit term =
            case SmtPointerTable.probe seen term of
              SmtPointerTable.Bound () => ()
            | SmtPointerTable.Unbound place =>
                (if !count >= limit then raise Full else count := !count+1;
                 if Term.is_comb term then
                   let val (operator,operand) = Term.dest_comb term
                   in visit operator; visit operand end
                 else if Term.is_abs term then raise Binder else ();
                 SmtPointerTable.settle seen place term ())
        in visit root; true end
        handle Full => (SmtPointerTable.clear seen;
                        dag_nodes_up_to limit root <= limit)
             | Binder => dag_nodes_up_to limit root <= limit
    in fits end

  (* Classification must certify absence over the stored DAG, not enumerate
     every path through its unfolded tree.  Finding a witness ends the scan;
     an incomplete bounded scan fails with a limit error, never false
     absence. *)
  fun contains_with_pruning prune predicate root =
    let
      exception Found
      val maximum = max_bv_replay_term_nodes
      fun inspect node =
        if not (prune node) andalso predicate node then raise Found else ()
      fun children depth node =
        if prune node then [] else term_children_under (depth > 0) node
    in
      (let
         val nodes = walk_dag children inspect (fn n => n <= maximum) root
       in
         if nodes <= maximum then false
         else raise_limit "contains_with_pruning"
           ("DAG of more than " ^ Int.toString maximum ^ " nodes")
       end)
      handle Found => true
    end

  val contains = contains_with_pruning (fn _ => false)

  (* The replay limits count the CPU time of the replaying thread, with a
     wall backstop, rather than wall time: on a machine that runs other
     work, or swaps, wall-time limits stopped replays that had used a
     tenth of their budget. *)
  fun within_cpu_time budget f x =
    SmtThreadClock.apply_within_budget budget f x

  fun raise_step_time_limit category case_id budget =
    raise_limit "with_resource_step_time"
      (category ^ " step " ^ case_id ^ " took more than " ^
       LargeInt.toString (Time.toSeconds budget) ^ " s of CPU time")

  (* A step-time budget bounds one of several methods tried for the same
     obligation: past it the method fails with a HOL_ERR, so the next one
     runs. *)
  fun with_resource_step_time category case_id f x =
    let val budget = max_step_time_for category in
      within_cpu_time budget f x
      handle Timeout.TIMEOUT _ =>
        raise_step_time_limit category case_id budget
    end

  fun with_bitblast_step_time case_id f x =
    with_resource_step_time "FloatingPoint" case_id f x

  (* NONE records only this clock's expiration. A timeout raised by
     the work keeps the ordinary step-time failure. *)
  fun try_resource_step_time category case_id f x =
    let
      val budget = max_step_time_for category
      fun work x =
        f x handle Timeout.TIMEOUT _ =>
          raise_step_time_limit category case_id budget
    in
      SOME (within_cpu_time budget work x)
      handle Timeout.TIMEOUT _ => NONE
    end

  datatype step_budget = Budgeted | Unbudgeted

  fun with_step_budget Budgeted category case_id f x =
        with_resource_step_time category case_id f x
    | with_step_budget Unbudgeted _ _ f x = f x

  (* The procedures for one obligation, in order.  A rung answers SOME,
     declines with a HOL_ERR, or returns NONE when, run [Budgeted], it
     ended by its own budget.  Each rung runs [Budgeted] in its place;
     if none answers, the rungs that returned NONE run again
     [Unbudgeted], in order. A lone rung runs [Unbudgeted] at once.
     The failure is the HOL_ERR of the last rung, by
     position, that declined, in whichever pass: a rung run again
     declines in its own place.  A rung is the procedure's own code with
     its own handlers: what it raises other than a HOL_ERR is converted
     where the procedure converts it, and the ladder passes it on. *)
  fun budget_ladder first rest =
    let
      datatype 'a outcome = Answer of 'a | Breach | Decline of exn
      fun attempt budget rung =
        (case rung budget of SOME result => Answer result | NONE => Breach)
        handle (error as Feedback.HOL_ERR _) => Decline error
      (* [outcomes], last rung first *)
      fun failure [] =
            raise Feedback.mk_HOL_ERR "SmtResource" "budget_ladder"
              "every procedure ran out"
        | failure (Decline error :: _) = raise error
        | failure (_ :: outcomes) = failure outcomes
      (* [steps], first rung first: each rung with its outcome in pass 1;
         [outcomes], last rung first *)
      fun retry [] outcomes = failure outcomes
        | retry ((rung, Breach) :: steps) outcomes =
            (case attempt Unbudgeted rung of
               Answer result => result
             | outcome => retry steps (outcome :: outcomes))
        | retry ((_, outcome) :: steps) outcomes =
            retry steps (outcome :: outcomes)
      fun budgeted [] steps = retry (List.rev steps) []
        | budgeted (rung :: rungs) steps =
            case attempt Budgeted rung of
              Answer result => result
            | outcome => budgeted rungs ((rung, outcome) :: steps)
    in
      case rest of
        [] => retry [(first, Breach)] []
      | _ => budgeted (first :: rest) []
    end

  (* The budget of the rung this thread runs (budget_rung), and whether
     a bound that steers it was reached during it.  A thread outside any
     rung, such as a worker another thread started, runs [Budgeted], as
     every bound did before rungs had budgets. *)
  val rung_scope : (step_budget * bool ref) option ThreadLocal.t =
    ThreadLocal.new ()

  fun current_scope () = Option.join (ThreadLocal.get rung_scope)

  fun current_budget () =
    case current_scope () of
      SOME (budget, _) => budget
    | NONE => Budgeted

  (* Called by a bound that steers the current rung, just before it
     raises what it raises when reached: a bound that the rung's
     [Unbudgeted] run lifts.  A bound that holds in both runs does not
     call it; the rung would only run again to fail the same way.  The
     record is the calling thread's: a bound reached in a thread the rung
     forks does not reach it.  Every bound that calls it runs in the
     rung's own thread; SmtThreadClock runs the work in its caller and
     only watches it from the thread it forks. *)
  fun budget_breached () =
    case current_scope () of
      SOME (_, breached) => breached := true
    | NONE => ()

  (* Run with a fresh breach record. Restore the caller's scope before
     continuing after a breach or propagating an exception. *)
  fun scoped_rung on_breach rung budget =
    let
      val breached = ref false
      fun enter () =
        let val outer = current_scope () in
          ThreadLocal.set (rung_scope, SOME (budget, breached));
          outer
        end
      fun restore outer = ThreadLocal.set (rung_scope, outer)
    in
      Portable.bracket enter restore (fn _ => rung ())
      handle error as Feedback.HOL_ERR _ =>
        if !breached then on_breach error else raise error
    end

  (* NONE tells the ladder to retry a rung that failed after its own
     bound recorded a breach. *)
  fun budget_rung rung budget =
    scoped_rung (fn _ => NONE) (SOME o rung) budget

  (* Try a sole procedure with its original bounds. If it failed after
     a breach, retry unbounded and retain the original HOL_ERR on a
     second decline. *)
  fun steering_rung_keep_error rung =
    scoped_rung (fn error =>
        budget_ladder (budget_rung rung) []
        handle Feedback.HOL_ERR _ => raise error)
      rung Budgeted

  (* METIS replay rungs: 1 s of the replaying thread's CPU time.  Past it
     the rung fails with a HOL_ERR, so the next rung runs.  METIS's own
     limits are off: its meter reads the process's CPU time, which garbage
     collection and other threads add to, and it is read only between
     slices of 4/3 s of that time, so it can't hold the rung to a number of
     inferences either. *)
  val max_metis_time = Time.fromSeconds 1

  (* metisTools.limit is global: while any thread is in a timed rung,
     METIS calls on other threads run without a limit their caller set.
     A per-thread limit needs a change in src/metis. *)
  val metis_unlimited =
    SmtSharedFlag.new "metisTools.limit" (metisTools.limit, mlibMeter.unlimited)

  fun with_metis_limit f x =
    within_cpu_time max_metis_time
      (SmtSharedFlag.with_setting metis_unlimited f) x
    handle Timeout.TIMEOUT _ =>
      raise ERR "with_metis_limit" "METIS exceeded 1 s of CPU time"

end
