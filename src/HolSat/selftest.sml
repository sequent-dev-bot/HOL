open HolKernel Parse boolLib testutils HolSatLib

val _ = HOLFlags.set_bflag (Parse.avoid_unicode, true)

(* These callbacks never run a SAT executable.  In particular, failures in
   command construction must get the same cleanup as solver/replay failures. *)
local
  open satConfig SatSolvers
  exception CleanupSentinel of unit ref
  val token = ref ()
  val primary = CleanupSentinel token
  val secondary = Fail "secondary cleanup failure"
  val duration = Time.fromSeconds 7
  fun same (CleanupSentinel x) (CleanupSentinel y) = x = y
    | same Interrupt Interrupt = true
    | same (Timeout.TIMEOUT x) (Timeout.TIMEOUT y) = x = y
    | same (Fail x) (Fail y) = x = y
    | same _ _ = false
  fun raised expected (Exn.Exn actual) = same expected actual
    | raised _ _ = false
  fun control name action =
    (tprint name; require_msg (check_result I) Bool.toString action ())
  fun put path text =
    let val out = TextIO.openOut path
    in dimacsTools.with_cleanup (fn () => TextIO.closeOut out)
         (fn () => TextIO.output (out,text)) () end
  fun exists path = OS.FileSys.access (path,[])
  fun make_solver only_true name run post =
    let val SatSolver fields = minisatp
    in SatSolver
      {name = name, URL = #URL fields,
       (* Access is checked, but this executable is never launched. *)
       executable = OS.Path.concat (Globals.HOLDIR,"bin/hol"),
       post_exe = Option.map (fn _ => "unused") post,
       notime_run = run, time_run = #time_run fields,
       post_run = (case post of SOME f => f | NONE => #post_run fields),
       only_true = only_true, failure_string = "UNSAT",
       start_string = "SAT", end_string = " 0"}
    end
  val named_solver = make_solver false
  fun solver run post = named_solver "cleanup-sentinel" run post

  (* A backend name does not establish ownership.  Check the fixed trace
     separately from the generated per-call names, before any child launch. *)
  fun fixed_trace_case present create input post error prove =
    let
      val trace = "resolve_trace"
      val text = "caller owned before command construction\n"
      val occupied = (ignore (OS.FileSys.isLink trace); true)
                     handle OS.SysErr _ => false
      val _ = if occupied then
                raise Fail "resolve_trace already exists in test directory"
              else ()
      val paths = ref (case input of NONE => [] | SOME p => [p])
      val calls = ref 0
      fun run _ (cnf,outfile) =
        (calls := !calls + 1;
         paths := [cnf,outfile,outfile^".proof",outfile^".stats"] @
           (case input of NONE => [!(dimacsTools.tmp_name ())] | SOME _ => []);
         put outfile "UNSAT\n";
         put (outfile^".proof") "sentinel proof";
         put (outfile^".stats") "sentinel stats";
         if create then put trace "invocation owned\n" else ();
         if post then "exit 0" else raise error)
      val backend = named_solver "zchaff" run
        (if post then SOME (fn _ => fn _ => raise error) else NONE)
      val conf = set_solver backend (set_term ``~(p /\ q)`` base_config)
      val conf = case input of NONE => conf | SOME p => set_infile p conf
      fun same_text () =
        let val stream = TextIO.openIn trace
        in dimacsTools.with_cleanup (fn () => TextIO.closeIn stream)
             TextIO.inputAll stream = text end
    in dimacsTools.with_cleanup
      (fn () => dimacsTools.clean_files (trace :: !paths))
      (fn () =>
        let val _ = if present then put trace text else ()
            val result = Exn.capture prove conf
        in !calls = 1 andalso raised error result andalso
           (if present then exists trace andalso same_text ()
            else exists trace = (create andalso Option.isSome input)) andalso
           List.all (fn p => exists p = Option.isSome input) (!paths)
        end) ()
    end
  val failures = [primary, Interrupt, Timeout.TIMEOUT duration]
  val _ = control "ZChaff pre-launch failures preserve caller trace bytes"
    (fn () => List.all (fn prove => List.all (fn error =>
      fixed_trace_case true false NONE false error prove) failures)
      [GEN_SAT, GEN_SAT_PROVE_ONLY,
       fn conf => GEN_SAT (set_flag_is_proved false conf)])
  val _ = control "ZChaff newly created trace drains on every failure"
    (fn () => List.all (fn post => List.all (fn error =>
      fixed_trace_case false true NONE post error GEN_SAT) failures)
      [false,true])
  val _ = control "ZChaff postprocessor failure preserves caller trace"
    (fn () => List.all (fn error =>
      fixed_trace_case true false NONE true error GEN_SAT) failures)
  val _ = control "ZChaff explicit input retains invocation files"
    (fn () => List.all (fn present =>
      let val input = OS.FileSys.tmpName ()
      in dimacsTools.with_cleanup (fn () => dimacsTools.clean_files [input])
        (fn () => (put input "p cnf 1 1\n1 0\n";
          fixed_trace_case present (not present) (SOME input) false
            primary GEN_SAT)) () end) [false,true])
  val _ = control "ZChaff pre-launch failure preserves dangling caller link"
    (fn () =>
      let val target = OS.FileSys.tmpName ()
          val trace = "resolve_trace"
          val _ = OS.FileSys.remove target
      in dimacsTools.with_cleanup (fn () => dimacsTools.clean_files [trace])
        (fn () =>
          (Posix.FileSys.symlink {old = target, new = trace};
           raised primary (Exn.capture GEN_SAT
             (set_solver (named_solver "zchaff"
               (fn _ => fn _ => raise primary) NONE)
               (set_term ``~(p /\ q)`` base_config))) andalso
           OS.FileSys.isLink trace andalso
           OS.FileSys.readLink trace = target)) () end)

  val _ = control "SAT resource scopes preserve the first exception"
    (fn () => List.all (fn error =>
      List.all (fn cleanup_error =>
        let val closed = ref false
            val result = Exn.capture
              (dimacsTools.with_cleanup
                (fn () => (closed := true; raise cleanup_error))
                (fn () => raise error)) ()
        in !closed andalso raised error result end)
        [secondary, Interrupt, Timeout.TIMEOUT duration])
      [primary, Interrupt, Timeout.TIMEOUT duration] andalso
      raised secondary (Exn.capture
        (dimacsTools.with_cleanup (fn () => raise secondary) (fn () => 1))
        ()) andalso
      dimacsTools.with_cleanup (fn () => ()) (fn () => 17) () = 17)

  (* Verify sidecars as well as the CNF and the tmpName placeholder.  The
     outer scope also cleans broken-test leftovers before reporting failure. *)
  fun callback_case input answer run_error post_error prove accept =
    let
      val paths = ref (case input of NONE => [] | SOME path => [path])
      val calls = ref 0
      val ready = ref false
      fun run _ (cnf,outfile) =
        (calls := !calls + 1;
         paths := [cnf,outfile,outfile^".proof",outfile^".stats"] @
           (case input of NONE => [!(dimacsTools.tmp_name ())] | SOME _ => []);
         ready := exists cnf;
         put outfile answer;
         put (outfile^".proof") "sentinel proof";
         put (outfile^".stats") "sentinel stats";
         case run_error of SOME error => raise error | NONE => "exit 0")
      val post = Option.map (fn error => fn _ => fn _ => raise error)
                            post_error
      val conf = set_solver (solver run post)
        (set_term ``~(p /\ q)`` base_config)
      val conf = case input of NONE => conf | SOME path => set_infile path conf
    in dimacsTools.with_cleanup (fn () => dimacsTools.clean_files (!paths))
         (fn () =>
           let val result = Exn.capture prove conf
           in !calls = 1 andalso !ready andalso accept result andalso
              List.all (fn path => exists path = Option.isSome input) (!paths)
           end) ()
    end
  fun failed error =
    callback_case NONE "UNSAT\n" (SOME error) NONE GEN_SAT (raised error)
  val _ = control "SAT callback failures remove all owned solver files"
    (fn () => List.all failed [primary, Interrupt, Timeout.TIMEOUT duration])
  val _ = if not Systeml.isUnix then () else
    control "interrupted MiniSat removes its scratch directory" (fn () =>
      let
        val base = OS.FileSys.tmpName ()
        val (partial,ready,fallback) =
          (base ^ ".partial",base ^ ".ready",base ^ ".scratch")
        fun sh s = "'" ^ String.translate
          (fn #"'" => "'\\''" | c => str c) s ^ "'"
        val inherited = sh (getOpt (OS.Process.getEnv "TMPDIR",""))
        fun run _ _ = String.concat
          ["if [ \"${TMPDIR-}\" = ",inherited," ]; then scratch=",sh fallback,
           "; else scratch=\"$TMPDIR/proof\"; fi\n",
           ": > \"$scratch\" && printf %s \"$scratch\" > ",sh partial,
           " && mv ",sh partial," ",sh ready," && exec sleep 30"]
        val backend = named_solver (getSolverName minisatp) run NONE
        val conf = set_solver backend (set_term ``~(p /\ q)`` base_config)
        fun await 0 = false
          | await n = exists ready orelse
              (OS.Process.sleep (Time.fromMilliseconds 10); await (n-1))
        fun interrupted () =
          Thread_Attributes.with_attributes
            Thread_Attributes.private_interrupts (fn _ =>
              let val target = Thread.self ()
                  val _ = Thread.fork (fn () =>
                    if await 2000 then Thread.interrupt target else (), [])
              in raised Interrupt (Exn.capture GEN_SAT conf) end)
      in
        dimacsTools.with_cleanup
          (fn () => dimacsTools.clean_files [base,partial,ready,fallback])
          (fn () =>
            if not (interrupted ()) orelse not (exists ready) then false
            else
              let val stream = TextIO.openIn ready
                  val scratch = dimacsTools.with_cleanup
                    (fn () => TextIO.closeIn stream) TextIO.inputAll stream
              in scratch <> fallback andalso not (exists scratch) andalso
                 not (exists (OS.Path.dir scratch)) end) ()
      end)

  val _ = control "SAT postprocessor failures remove all owned solver files"
    (fn () => List.all (fn error =>
      callback_case NONE "UNSAT\n" NONE (SOME error) GEN_SAT (raised error))
      [primary, Interrupt, Timeout.TIMEOUT duration])
  val _ = control "MiniSat failure preserves unrelated fixed trace files"
    (fn () =>
      let val path = "resolve_trace"
          val existed = exists path
          val _ = if existed then () else put path "caller owned\n"
      in dimacsTools.with_cleanup
           (fn () => if existed then () else dimacsTools.clean_files [path])
           (fn () => failed primary andalso exists path) ()
      end)
  val _ = control "SAT callback cleanup preserves caller-owned files"
    (fn () =>
      let val input = OS.FileSys.tmpName ()
      in dimacsTools.with_cleanup (fn () => dimacsTools.clean_files [input])
           (fn () =>
             (put input "p cnf 1 1\n1 0\n";
              callback_case (SOME input) "UNSAT\n" (SOME primary) NONE
                GEN_SAT (fn result => raised primary result andalso
                  dimacsTools.readDimacs input ~~ ``v1:bool``))) ()
      end)
  val _ = control "SAT result parsing preserves prefixes and error order"
    (fn () =>
      let
        val input = OS.FileSys.tmpName ()
        val backend = solver (fn _ => fn _ => ":") NONE
        val output = input ^ "." ^ getSolverName backend
        val sva = Array.fromList [T, ``p:bool``, ``q:bool``]
        fun status text =
            (put output text; satTools.invokeSat_status backend sva input)
        fun failure text =
            (ignore (status text); "")
            handle HOL_ERR error => Feedback.message_of error
        val overflow = case Int.maxInt of
            SOME maximum => Int.toString maximum ^ "0"
          | NONE => "+"
      in dimacsTools.with_cleanup
           (fn () => dimacsTools.clean_files [input, output])
           (fn () =>
             satTools.parseSat ("[","]")
               (Substring.substring ("skip[1junk\t+2\n-3 ~4x]skip",4,18))
               = [1,2,~3,~4] andalso
             status "SAT\t1suffix\n-2 +1 0 ignored" = SOME () andalso
             failure "SAT 20 0" = "lookup_sat_numError: 20\n" andalso
             failure "SAT -20 31 0" = "lookup_sat_numError: 20\n" andalso
             failure "SAT 20 + 2 0" = "parseSat" andalso
             failure ("SAT 20 " ^ overflow ^ " 0") = "parseSat") ()
      end)
  val _ = control "Partial SAT models preserve order and signed literals"
    (fn () =>
      let
        val input = OS.FileSys.tmpName ()
        val backend = make_solver true "partial-model" (fn _ => fn _ => ":")
          NONE
        val output = input ^ "." ^ getSolverName backend
        val (a,b,c,d) = (``a:bool``,``b:bool``,``c:bool``,``d:bool``)
        val sva = Array.fromList [T,b,d,c,a]
        val entries = [(a,4),(b,1),(c,3),(d,2)]
        val vars = dimacsTools.SVM.mkDict Term.compare
        val svm = (5,List.foldl (fn ((v,n),m) =>
          dimacsTools.SVM.insert (m,v,(v,n))) vars entries)
        fun model text =
          (put output text; satTools.invokeSat backend T NONE NONE svm sva
                                               input)
        fun gives text expected =
          case model text of
              SOME literals => ListPair.allEq (op ~~) (literals,expected)
            | NONE => false
      in dimacsTools.with_cleanup
           (fn () => dimacsTools.clean_files [input, output])
           (fn () =>
             gives "SAT 3 -2 3 0"
               [c,mk_neg d,c,mk_neg a,mk_neg b,mk_neg d] andalso
             gives "SAT 3 2 3 0" [c,d,c,mk_neg a,mk_neg b] andalso
             ((ignore (model "SAT 20 -21 0"); false)
              handle HOL_ERR error => Feedback.message_of error =
                "lookup_sat_numError: 20\n")) ()
      end)
  val _ = control "DIMACS input preserves signed and completed models"
    (fn () =>
      let
        val input = OS.FileSys.tmpName ()
        val name = "dimacs-model"
        val output = input ^ "." ^ name
        fun check only_true answer expected =
          let
            fun run _ (_,outfile) = (put outfile answer; ":")
            val backend = make_solver only_true name run NONE
            val conf = set_flag_is_proved false
              (set_solver backend (set_infile input base_config))
          in (GEN_SAT conf; false)
             handle SAT_cex th => null (hyp th) andalso concl th ~~ expected
          end
      in dimacsTools.with_cleanup
           (fn () => dimacsTools.clean_files [input,output])
           (fn () =>
             (put input "p cnf 3 3\n-2 0\n3 0\n-1 0\n";
              check false "SAT 3 -2 -1 0"
                ``(v3 /\ ~v2 /\ ~v1) ==> ~(~v2 /\ v3 /\ ~v1)`` andalso
              check true "SAT 3 0"
                ``(v3 /\ ~v1 /\ ~v2) ==> ~(~v2 /\ v3 /\ ~v1)``)) ()
      end)
  val _ = control "Proof-only DIMACS checks the input used for replay"
    (fn () =>
      let
        val input = OS.FileSys.tmpName ()
        fun run _ (cnf, outfile) =
          (put cnf "p cnf 1 1\n1 0\n"; put outfile "UNSAT\n"; "exit 0")
        val backend = solver run NONE
        val output = input ^ "." ^ getSolverName backend
        val conf = set_solver backend (set_infile input base_config)
      in dimacsTools.with_cleanup
           (fn () => dimacsTools.clean_files [input, output])
           (fn () =>
             (put input "p cnf 65536 2\n61439 0\n-61439 0\n";
              let val (problem,count,sva) =
                    dimacsTools.readDimacsWithCount input
                  val th = GEN_SAT_PROVE_ONLY conf
              in count = 1 andalso Array.length sva = 65537 andalso
                 Array.sub (sva,1) ~~ T andalso
                 Array.sub (sva,61439) ~~ ``v61439:bool`` andalso
                 null (hyp th) andalso concl th ~~ mk_neg problem andalso
                 concl th ~~ ``~(v61439 /\ ~v61439)``
              end)) ()
      end)
  val _ = control "SAT result/failure paths remove owned solver files"
    (fn () =>
      callback_case NONE "SAT 1 2 0\n" NONE NONE GEN_SAT_PROVE_ONLY
        (fn Exn.Exn (SAT_satisfiable _) => true | _ => false) andalso
      callback_case NONE "SAT 1 2 0\n" NONE NONE
        (fn conf => GEN_SAT (set_flag_is_proved false conf))
        (fn Exn.Exn (SAT_cex _) => true | _ => false) andalso
      callback_case NONE "UNSAT\n" NONE NONE
        (fn conf => GEN_SAT (set_flag_is_proved false conf))
        (fn Exn.Res th => concl th ~~ ``~(p /\ q)`` | _ => false) andalso
      callback_case NONE "SAT not-an-integer 0\n" NONE NONE GEN_SAT
        (fn Exn.Exn (HOL_ERR _) => true | _ => false) andalso
      callback_case NONE "SAT not-an-integer 0\n" NONE NONE GEN_SAT_PROVE_ONLY
        (fn Exn.Exn (HOL_ERR _) => true | _ => false) andalso
      callback_case NONE "SAT 999 -1 0\n" NONE NONE GEN_SAT_PROVE_ONLY
        (fn Exn.Exn (HOL_ERR _) => true | _ => false) andalso
      callback_case NONE "SAT 1 2 0\n" NONE NONE GEN_SAT
        (fn Exn.Exn (SAT_cex _) => true | _ => false) andalso
      callback_case NONE "SAT -1 -2 0\n" NONE NONE GEN_SAT
        (fn Exn.Exn satTools.satCheckError => true | _ => false))

  val _ = control "SAT model checking handles duplicate and nested atoms"
    (fn () =>
      let
        val first = ``(f : (bool -> bool) -> bool) (\x. x)``
        val second = ``(f : (bool -> bool) -> bool) (\y. y)``
        val negative = mk_neg second
        val inner = ``~(p:bool)``
        val outer = ``(g:bool -> bool) p``
        fun checks model goal =
            let val th = satTools.satCheck model goal
            in null (hyp th) andalso
               concl th ~~ mk_imp (list_mk_conj model,goal)
            end
      in checks [first, second] first andalso
         checks [first, negative] (mk_neg first) andalso
         checks [negative, first] second andalso
         checks [inner, outer] (mk_conj (outer,inner)) andalso
         checks [mk_conj (first,negative), outer]
           (mk_conj (mk_neg first,outer))
      end)

  (* Keep the legacy ordinary-I/O classification; only terminal I/O causes
     must escape rather than being classified as an UNSAT response. *)
  fun invoke error = satTools.invokeSat
    (solver (fn _ => fn _ => raise error) NONE) T NONE NONE
    (1,Redblackmap.mkDict Term.compare) (Array.fromList [T]) "unused"
  val ordinary_io = IO.Io
    {name = "sentinel", function = "callback", cause = Fail "ordinary"}
  fun terminal_io error = IO.Io
    {name = "sentinel", function = "callback", cause = error}
  val _ = control "SAT callback ordinary I/O classification is unchanged"
    (fn () => not (Option.isSome (invoke ordinary_io)) andalso
      raised primary (Exn.capture invoke primary) andalso
      List.all (fn error =>
        case Exn.capture invoke (terminal_io error) of
          Exn.Exn (IO.Io {cause,...}) => same error cause | _ => false)
        [Interrupt, Timeout.TIMEOUT duration])
in
  val _ = ()
end

(* #1170: SAT_ORACLE used to fabricate a bogus theorem on inputs whose
   negated form has a top-level conjunct that boolean-simplifies to F.
   For ``b ==> T`` the negation is ``b /\ ~T``; presimp turns ``~T`` into
   ``F``, but the F conjunct was silently dropped from the CNF passed to
   MiniSAT, which then declared satisfiability. SAT_ORACLE skipped the
   model-check that SAT_PROVE relies on and returned a bogus
   |- b ==> ~(b ==> T). The fix short-circuits in to_cnf when a conjunct
   reduces to F, so MiniSAT is never invoked for this case (and so the
   test does not depend on a working MiniSAT installation). *)
val _ = tprint "SAT_ORACLE proves `b ==> T` (#1170)"
val _ = require_msg
          (check_result (fn th => concl th ~~ ``b ==> T``))
          thm_to_string
          SAT_ORACLE
          ``b ==> T``

(* Definitional CNF uses a shared root assumption while replaying the
   resolution trace; the returned proof must still discharge that root. *)
val _ = tprint "SAT_PROVE discharges definitional CNF roots"
val _ = require_msg
          (check_result (fn th => null (hyp th) andalso
            concl th ~~ ``(p /\ q) ==> (q /\ p)``))
          thm_to_string
          SAT_PROVE
          ``(p /\ q) ==> (q /\ p)``

(* Proof-only mode checks UNSAT certificates but never reconstructs a model
   theorem for a satisfying assignment that the caller will discard. *)
val _ = tprint "SAT_PROVE_ONLY checks UNSAT proofs"
val _ = require_msg
          (check_result (fn th => null (hyp th) andalso
            concl th ~~ ``(p /\ q) ==> (q /\ p)``))
          thm_to_string
          SAT_PROVE_ONLY
          ``(p /\ q) ==> (q /\ p)``

val _ = tprint "SAT_PROVE_ONLY rejects SAT instances"
val _ = require_msg
          (check_result (fn rejected => rejected))
          Bool.toString
          (fn tm => (ignore (SAT_PROVE_ONLY tm); false)
             handle SAT_satisfiable _ => true)
          ``p \/ q``

(* Explicit CNF counts propositional atoms, which need not be HOL
   variables.  Here P is the only free variable but P T and P F are
   distinct DIMACS atoms.  Proof-only mode must also override an oracle
   flag supplied in the configuration. *)
val _ = tprint "explicit CNF counts compound Boolean atoms"
val _ = require_msg
          (check_result (fn th =>
            let val (oracles, axioms) = Tag.dest_tag (tag th)
            in null (hyp th) andalso
               concl th ~~ ``~((P:bool->bool) T /\ ~P T /\ P F /\ ~P F)``
               andalso List.all (fn name => name = "DISK_THM") oracles
               andalso null axioms
            end))
          thm_to_string
          (fn tm => GEN_SAT_PROVE_ONLY
            (satConfig.set_flag_is_proved false
              (satConfig.set_flag_is_cnf true
                (satConfig.set_term tm satConfig.base_config))))
          ``(P:bool->bool) T /\ ~P T /\ P F /\ ~P F``

val _ = tprint "explicit CNF counts a negated compound as one atom"
val _ = require_msg (check_result (fn count => count = 4)) Int.toString
          (fn tm => #2 (def_cnf.explicit_cnf NONE tm))
          ``~(~(p \/ q) /\ p /\ q /\ ~(~p))``

val _ = tprint "proof-only explicit CNF rejects SAT without model checking"
val _ = require_msg
          (check_result (fn rejected => rejected))
          Bool.toString
          (fn tm =>
            (ignore (GEN_SAT_PROVE_ONLY
              (satConfig.set_flag_is_cnf true
                (satConfig.set_term tm satConfig.base_config)));
             false)
            handle SAT_satisfiable _ => true)
          ``(P:bool->bool) T /\ ~P F``

(* These controls force the boundary rather than letting a missing external
   solver silently turn a certificate test into an internal DPLL test. *)
local
  open satConfig SatSolvers
  fun checked expected th =
    let val (oracles, axioms) = Tag.dest_tag (tag th)
    in null (hyp th) andalso concl th ~~ expected andalso null axioms
       andalso List.all (fn s => s = "DISK_THM") oracles end
  fun control name action =
    (tprint name;
     require_msg (check_result I) Bool.toString action ())
  fun config cnf = set_flag_is_cnf true (set_term cnf base_config)
  val valid = ``(p /\ q) ==> (q /\ p)``
  val invalid = ``p \/ q``
  val cnf = ``p /\ ~p``
  val compound = ``(P:bool->bool) T /\ ~P F``
  fun sat_only conf =
    (GEN_SAT_PROVE_ONLY conf; false) handle SAT_satisfiable _ => true
  fun model conf goal =
    (GEN_SAT conf; false) handle SAT_cex th =>
      let val (assignment, denied) = dest_imp (concl th)
          val verified = satTools.satCheck (strip_conj assignment) denied
      in checked (concl th) th andalso checked (concl th) verified
         andalso denied ~~ mk_neg goal end
  fun named_solver_at name path =
    let val SatSolver fields = minisatp
    in SatSolver
      {name = name, URL = #URL fields, executable = path,
       post_exe = NONE, notime_run = #notime_run fields,
       time_run = #time_run fields, post_run = #post_run fields,
       only_true = #only_true fields, failure_string = #failure_string fields,
       start_string = #start_string fields, end_string = #end_string fields}
    end
  fun solver_at path = named_solver_at (getSolverName minisatp) path
  val missing = OS.FileSys.tmpName ()
  val _ = OS.FileSys.remove missing
  fun internal conf = set_solver (solver_at missing) conf
  val _ = control "ordinary missing-solver checked UNSAT/model contracts"
    (fn () => checked valid (GEN_SAT (internal (set_term valid base_config)))
      andalso model (internal (set_term invalid base_config)) invalid)
  val _ = control "ordinary CNF finds a free variable after a shared prefix"
    (fn () =>
      let
        fun shared 0 (term,_) = term
          | shared depth (left,right) =
              shared (depth-1) (mk_eq (left,right),left)
        val atom = mk_eq (shared 12 (T,F),mk_var ("p",bool))
        val clauses = mk_conj (atom,mk_neg atom)
      in
        model (internal (config clauses)) clauses
      end)
  val _ = control "CNF preprocessing reuses visits to shared subterms"
    (fn () =>
      let
        val apply = mk_var ("shared",bool --> bool --> bool)
        fun shared 0 (left,_) = left
          | shared n (left,right) =
              shared (n-1) (list_mk_comb (apply,[left,right]),left)
        val atom = shared 55 (mk_var ("p",bool),mk_var ("q",bool))
        val goal = mk_neg (mk_conj (atom,F))
      in checked goal (SAT_PROVE_ONLY goal) end)
  val _ = control "definitional CNF reuses shared Boolean subcircuits"
    (Timeout.apply (Time.fromSeconds 30) (fn () =>
        let
          val x = mk_var ("shared_x",bool)
          val y = mk_var ("shared_y",bool)
          val depth = 50
          fun count circuit =
            let val (_,variables,_,clauses) =
                  def_cnf.to_cnf false (mk_eq (x,circuit))
            in (variables,Array.length clauses) end
          fun repeat extend = count (funpow depth extend x)
          val fibonacci = fst (funpow depth
            (fn (left,right) => (mk_eq (left,right),left))
            (x,y))
          fun diamond width t =
            mk_eq (t,funpow width (fn u => mk_eq (mk_neg y,u)) t)
          fun wide width =
            let val gates = (width+1) * depth
            in repeat (diamond width) = (gates+4,4*gates+7) end
          fun conditional width =
            let
              fun diamond t =
                mk_cond (x,t,funpow width
                  (fn u => mk_cond (mk_cond (y,x,y),x,u)) t)
              val gates = (width+1) * depth
            in repeat diamond = (gates+4,5*gates+10) end
        in repeat (fn t => mk_eq (t,t)) = (depth + 2,4 * (depth + 1) + 1)
           andalso
           repeat (fn t => mk_eq (t,mk_neg t)) =
             (2 * depth + 2,6 * depth + 5)
           andalso
           repeat (fn t => mk_eq (mk_neg t,mk_disj (t,x))) =
             (3 * depth + 2,9 * depth + 5)
           andalso wide 2 andalso wide 7 andalso wide 40
           andalso conditional 7
           andalso count fibonacci = (depth + 3,4 * depth + 5)
        end))
  val _ = control "definitional CNF checks repeated conditionals"
    (Timeout.apply (Time.fromSeconds 30) (fn () =>
        let
          val x = mk_var ("shared_cond",bool)
          val depth = 20
          val circuit = funpow depth (fn t => mk_cond (t,t,t)) x
          val (_,variables,_,clauses) =
            def_cnf.to_cnf false (mk_eq (x,circuit))
          val goal = mk_eq (x,circuit)
        in variables = depth + 2 andalso Array.length clauses = 5 * depth + 5
           andalso checked goal (SAT_PROVE_ONLY goal)
        end))
  val _ = control "ordinary DPLL preserves definitional refutations and models"
    (fn () =>
      let
        val goal = ``(p <=> q) ==> (q <=> p)``
        val invalid = ``~(p <=> q)``
        val (cnfv,_,lfn,clauses) = def_cnf.to_cnf false (mk_neg invalid)
        val (_,initial,_,premises) = dpll.prepareDPLL (cnfv,lfn,clauses)
        val expected = case dpll.CoreDPLL initial of
            dpll.Sat f => concl (dpll.mk_model_thm cnfv lfn invalid f)
          | dpll.Unsat _ => raise Fail "expected a DPLL countermodel"
      in
        isSome cnfv andalso not (null premises) andalso
        checked goal (GEN_SAT (internal (set_term goal base_config)))
        andalso
        ((GEN_SAT (internal (set_term invalid base_config)); false)
         handle SAT_cex th => checked expected th)
      end)
  val _ = control "ordinary DPLL preserves clausal refutations and models"
    (fn () =>
      let
        val goal = ``~(p /\ (~p \/ q) /\ ~q)``
        val invalid = ``~(p /\ (~p \/ q))``
        val (cnfv,_,lfn,clauses) = def_cnf.to_cnf false (mk_neg invalid)
        val (_,initial,_,_) = dpll.prepareDPLL (cnfv,lfn,clauses)
        val expected = case dpll.CoreDPLL initial of
            dpll.Sat f => concl (dpll.mk_model_thm cnfv lfn invalid f)
          | dpll.Unsat _ => raise Fail "expected a DPLL countermodel"
      in
        cnfv = NONE andalso Redblackmap.numItems lfn = 0 andalso
        checked goal (GEN_SAT (internal (set_term goal base_config)))
        andalso
        ((GEN_SAT (internal (set_term invalid base_config)); false)
         handle SAT_cex th => checked expected th)
      end)
  val _ = control "ordinary DPLL rejects inconsistent prepared clauses"
    (fn () =>
      let
        val goal = ``~(p /\ ~p)``
        val (cnfv,_,lfn,clauses) = def_cnf.to_cnf false (mk_neg goal)
        val (literal,_) = Array.sub (clauses,0)
        val _ = Array.update (clauses,0,(literal,TRUTH))
      in
        (dpll.DPLL_TAUT_PREPARED goal cnfv lfn clauses; false)
        handle HOL_ERR error => Feedback.top_function_of error = "MP"
      end)
  val _ = control "proof-only missing-solver CNF and compound SAT contracts"
    (fn () => checked (mk_neg cnf)
        (GEN_SAT_PROVE_ONLY (internal (config cnf))) andalso
      sat_only (internal (config compound)) andalso
      sat_only (internal (set_term invalid base_config)) andalso
      sat_only (set_term F base_config))
  val _ = control "missing solvers do not write generated DIMACS"
    (fn () =>
      let val previous = !(dimacsTools.tmp_name ())
          val conf = internal (set_term valid base_config)
      in checked valid (GEN_SAT conf) andalso
         checked valid (GEN_SAT_PROVE_ONLY conf) andalso
         !(dimacsTools.tmp_name ()) = previous
      end)
  val _ = control "DPLL negative units preserve the model and refutation"
    (fn () =>
      let
        val variable = ``p:bool``
        val contradiction = ``~p /\ p``
        val model = case dpll.CoreDPLL (ASSUME (mk_neg variable)) of
            dpll.Sat assignment => assignment variable ~~ F
          | dpll.Unsat _ => false
        val refutation = case dpll.CoreDPLL (ASSUME contradiction) of
            dpll.Unsat th =>
              (case hyp th of [source] => source ~~ contradiction
                            | _ => false) andalso
              checked (mk_neg contradiction) (NOT_INTRO (DISCH_ALL th))
          | dpll.Sat _ => false
      in model andalso refutation end)
  val _ = control "DPLL forced units preserve compound models and hypotheses"
    (fn () =>
      let
        val atom = ``p:bool = q``
        fun model unit value = case dpll.CoreDPLL (ASSUME unit) of
            dpll.Sat assignment => assignment atom ~~ value
          | dpll.Unsat _ => false
        val marker = ``marker:bool``
        fun refute source =
          case dpll.CoreDPLL (ADD_ASSUM marker (ASSUME source)) of
              dpll.Unsat th =>
                concl th ~~ F andalso length (hyp th) = 2 andalso
                List.exists (aconv marker) (hyp th) andalso
                List.exists (aconv source) (hyp th)
            | dpll.Sat _ => false
      in model atom T andalso model (mk_neg atom) F andalso
         refute ``(p \/ q) /\ F`` andalso refute ``p /\ ~p`` andalso
         refute ``(p = q) /\ ~(p = q)``
      end)
  val _ = control "DPLL simplifies constant units and selected atoms"
    (fn () =>
      let
        val variable = ``p:bool``
        fun model source expected =
          case dpll.CoreDPLL (ASSUME source) of
              dpll.Sat assignment => assignment variable ~~ expected
            | dpll.Unsat _ => false
        val unsat = ``T /\ ~T``
        val (_,_,lfn,clauses) = def_cnf.explicit_cnf NONE (mk_neg unsat)
      in model ``T /\ T /\ T`` T andalso
         model ``~F /\ ~p`` F andalso model ``T \/ T`` T andalso
         (case dpll.DPLL_REFUTE lfn clauses of
              SOME th => concl th ~~ F andalso
                (case hyp th of [source] => source ~~ unsat | _ => false)
            | NONE => false)
      end)
  val _ = control "DPLL chooses the first unit before counting literals"
    (fn () => List.all (fn formula =>
      dpll.find_splitting_var formula ~~ ``r:bool``)
      [``((p \/ q) /\ ~r) /\ s``, ``(p \/ q) /\ (~r /\ s)``])
  val _ = control "DPLL keeps frequency counts and tie order without units"
    (fn () => dpll.find_splitting_var ``(q \/ p) /\ (~q \/ r)`` ~~ ``q:bool``
      andalso dpll.find_splitting_var ``(q \/ p) /\ (s \/ r)`` ~~ ``p:bool``)
  val _ = control "DPLL counts both signs of a compound atom once per use"
    (fn () =>
      dpll.find_splitting_var
        ``((r \/ (p:bool = q)) \/ s) /\ (~(p = q) \/ t)`` ~~ ``p:bool = q``)
  val _ = control "balanced and asymmetric explicit CNF preserve clause order"
    (fn () =>
      let
        val clauses = [``p:bool``, ``q \/ r``, ``~p``, ``s:bool``]
        fun check goal =
          let
            val (_, count, _, projected) =
                def_cnf.explicit_cnf NONE (mk_neg goal)
            val pairs = Array.foldr (op ::) [] projected
          in count = 4 andalso
             ListPair.allEq
               (fn (term,(clause,th)) =>
                 term ~~ clause andalso clause ~~ concl th andalso
                 (case hyp th of [source] => source ~~ goal | _ => false))
               (clauses,pairs) andalso
             checked (mk_neg goal)
               (GEN_SAT_PROVE_ONLY (internal (config goal)))
          end
      in List.all check [``(p /\ (q \/ r)) /\ (~p /\ s)``,
                         ``((p /\ (q \/ r)) /\ ~p) /\ s``]
      end)
  val _ = control "CNF numbering respects alpha equivalence and collisions"
    (fn () =>
      let
        val source = ``(x:bool) /\ l /\ (!a:bool. P a) /\ ~(!b:bool. P b)``
        val (_,count,_,clauses) = def_cnf.explicit_cnf NONE (mk_neg source)
        val reverse = dimacsTools.number_dimacs_clauses count clauses
        fun matches (i,t) = dimacsTools.lookup_sat_num reverse i ~~ t
      in count = 3 andalso
         List.all matches [(1,``x:bool``),(2,``l:bool``),(3,``!c:bool. P c``)]
      end)
  val _ = control "proof-only missing-proof fallback preserves explicit CNF"
    (fn () => checked (mk_neg cnf)
        (GEN_SAT_PROVE_ONLY (set_proof missing (config cnf))) andalso
      sat_only (set_proof missing (config compound)))
  val _ = control "proof-only fallback handles empty, unit and non-unit CNF"
    (fn () =>
      let
        val nonunit =
          ``((p \/ q) /\ (~p \/ q)) /\ ((p \/ ~q) /\ (~p \/ ~q))``
        val negative_units = ``((p \/ q \/ r) /\ ~p) /\ (~q /\ ~r)``
        val positive_units = ``((~p \/ ~q \/ ~r) /\ p) /\ (q /\ r)``
        fun refute goal = checked (mk_neg goal)
            (GEN_SAT_PROVE_ONLY (internal (config goal)))
      in
        not (isSome (dpll.DPLL_REFUTE
          (Redblackmap.mkDict Term.var_compare) (Array.fromList []))) andalso
        refute F andalso sat_only (internal (config invalid)) andalso
        refute nonunit andalso refute negative_units andalso
        sat_only (internal (config ``~p /\ ~q /\ (~r \/ s)``)) andalso
        refute positive_units andalso
        checked valid
          (GEN_SAT_PROVE_ONLY (internal (set_term valid base_config)))
      end)
  val _ = control "proof-only DPLL preserves negative unit hypotheses and tags"
    (fn () =>
      let
        val source = ``~(P (x:'a):bool) /\ (P x \/ y) /\ ~y``
        val marker = ``marker:bool``
        val (_,_,lfn,clauses) = def_cnf.explicit_cnf NONE (mk_neg source)
        val oracle = tag (mk_oracle_thm "dpll_test_oracle" ([],T))
        val axiom = Tag.ax_tag (Nonce.mk "dpll_test_axiom")
        val tagged = Array.tabulate (Array.length clauses, fn i =>
          let val (clause,th) = Array.sub (clauses,i) in
            (clause, if i = 0 then add_tag (oracle,ADD_ASSUM marker th)
                     else add_tag (axiom,th))
          end)
      in
        case dpll.DPLL_REFUTE lfn tagged of
            SOME th =>
              let val (oracles,axioms) = Tag.dest_tag (tag th)
              in concl th ~~ F andalso length (hyp th) = 2 andalso
                 List.exists (aconv marker) (hyp th) andalso
                 List.exists (aconv source) (hyp th) andalso
                 List.exists (fn name => name = "dpll_test_oracle") oracles
                 andalso axioms = #2 (Tag.dest_tag axiom)
              end
          | NONE => false
      end)
  val _ = control "proof-only DPLL rewrites schematic negative units"
    (fn () =>
      let
        val universal = ``!(x:bool). ~(P x)``
        val (x,_) = dest_forall universal
        val term_unit = SPEC x (ASSUME universal)
        val term_instance = ASSUME ``(P:bool->bool) y``
        val parameter = Type.mk_vartype "'a"
        val atom = mk_comb (boolSyntax.mk_arb (Type.--> (parameter,bool)),
                            boolSyntax.mk_arb parameter)
        val type_unit = SPEC atom (ASSUME ``!b:bool. ~b``)
        val type_instance = ASSUME (Term.inst [parameter |-> bool] atom)
        val lfn = Redblackmap.mkDict Term.var_compare
        fun refutes unit instance =
          let val clauses = Array.fromList (List.map (fn th => (concl th,th))
                [unit,instance])
          in
            case dpll.DPLL_REFUTE lfn clauses of
                SOME th => concl th ~~ F andalso
                  HOLset.equal (hypset th,
                    HOLset.union (hypset unit,hypset instance))
              | NONE => false
          end
      in refutes term_unit term_instance andalso
         refutes type_unit type_instance
      end)
  val _ = control "ordinary missing-proof checked UNSAT/model contracts"
    (fn () => checked valid
        (GEN_SAT (set_flag_is_cnf false (set_proof missing
          (set_term valid base_config)))) andalso
      model (set_flag_is_cnf false (set_proof missing
        (set_term invalid base_config))) invalid)

  val trace = OS.FileSys.tmpName ()
  fun with_trace bytes action =
    let val out = BinIO.openOut trace
        val _ = BinIO.output (out, Word8Vector.fromList
          (List.map Word8.fromInt bytes))
        val _ = BinIO.closeOut out
        val result = Exn.capture action (set_proof trace (config cnf))
        val _ = OS.FileSys.remove trace
    in Exn.release result end
  val _ = control "ZChaff fallback and malformed replay preserve caller trace"
    (fn () =>
      let val path = "resolve_trace"
          val text = "caller owned during fallback/replay\n"
          val backend = named_solver_at "zchaff" missing
          fun zconf conf = set_solver backend conf
          fun preserved () =
            let val stream = TextIO.openIn path
            in dimacsTools.with_cleanup (fn () => TextIO.closeIn stream)
                 TextIO.inputAll stream = text end
          fun fallback prove conf =
            checked valid (prove (zconf conf)) andalso preserved ()
      in dimacsTools.with_cleanup (fn () => dimacsTools.clean_files [path])
        (fn () =>
          let val out = TextIO.openOut path
              val _ = TextIO.output (out,text)
              val _ = TextIO.closeOut out
              val conf = set_term valid base_config
              val proof = set_flag_is_cnf false (set_proof missing conf)
          in List.all (fn prove => fallback prove conf andalso
               fallback prove proof) [GEN_SAT,GEN_SAT_PROVE_ONLY] andalso
             with_trace [] (fn conf =>
               ((GEN_SAT (zconf conf); false)
                 handle Domain => preserved () | Subscript => preserved ()
                      | HOL_ERR _ => preserved ()))
          end) ()
      end)
  val roots = [2,0,0,4,1,0]
  val forward = [5,2,1,0]
  val backward = [3,1,2,0]
  fun trace_proves bytes problem = with_trace bytes (fn conf =>
    checked (mk_neg problem) (GEN_SAT_PROVE_ONLY (set_term problem conf)))
  fun bad_trace bytes problem = with_trace bytes (fn conf =>
    ((GEN_SAT_PROVE_ONLY (set_term problem conf); false)
     handle HOL_ERR _ => true | Domain => true | Subscript => true))
  val _ = control "binary resolution: both pivots, factoring and deletion"
    (fn () => trace_proves (roots @ forward) cnf andalso
      trace_proves (roots @ backward) cnf andalso
      trace_proves (roots @ forward) ``(p \/ p) /\ ~p`` andalso
      trace_proves (roots @ [3,0] @ forward) cnf)
  val _ = control "binary resolution across buffers and integer widths"
    (fn () =>
      let
        (* Leave one byte in the first block after the roots and
           deletion records. Encode the same chain in every width. *)
        val padding = [128,3,0] @
          List.concat (List.tabulate (4091,fn _ => [3,0]))
        val chain = [192,0,0,5,160,0,2,128,1,0]
        val extended = [224,0,0,0,0,0,0,0,5,2,1,0]
        fun check prefix =
          trace_proves (prefix @ chain) cnf andalso
          trace_proves (prefix @ extended) cnf andalso
          List.all (fn partial => bad_trace (prefix @ partial) cnf)
            [[128],[160,0],[192,0,0],[224,0,0,0,0,0,0,0]]
      in check roots andalso check (roots @ padding) end)
  val _ = control "mixed-sign clause refutation needs every complement"
    (fn () =>
      let
        val problem = ``(p \/ ~q \/ p \/ r \/ ~s) /\ s /\ ~r /\ q /\ ~p``
        (* Right-to-left numbering gives s, r, p, q. MiniSat factors p. *)
        val clauses = [2,1,1,2,3,0, 4,0,0, 6,3,0, 8,6,0, 10,5,0]
        val chain = clauses @ [11,1,4,4,3,7,2]
      in trace_proves (chain @ [6,1,0]) problem andalso
         bad_trace (chain @ [0]) problem
      end)
  val _ = control "explicit certificate reuses DIMACS numbering without a file"
    (fn () =>
      let
        val previous = !(dimacsTools.tmp_name ())
        (* The first clause numbers q before p. Resolve p, then q. *)
        val bytes = [2,0,2,0,4,3,0,6,1,0,7,4,2,2,1,0]
      in trace_proves bytes ``(p \/ q) /\ (~p /\ ~q)`` andalso
         !(dimacsTools.tmp_name ()) = previous
      end)
  val _ = control "binary resolution: malformed/incomplete traces reject"
    (fn () => List.all (fn bytes => bad_trace bytes cnf)
      [[], [128], [2,0], [2,0,0], [0,0,0], [6,0,0],
       roots @ [1,2,1,0], roots @ [5,2,0,0], roots @ [5,1,1,0]]
      andalso bad_trace (roots @ forward) ``p /\ q``)

  val _ = control "binary cache: future uses and final result survive"
    (fn () =>
      let
        val result = Exn.capture (HOLFlags.with_bflags
          [(minisatResolve.sat_profile_flag, true)] (fn () =>
          let
            (* Exercise both streaming small files and buffered large
               files. Deletions neither consume IDs nor revoke facts. *)
            val padding = List.concat
              (List.tabulate (32768,fn _ => [128,129,0]))
            fun retained suffix =
              trace_proves (roots @ [3,0] @ forward @ [7,2,2,0] @ suffix) cnf
          in List.all retained [[],padding] end)) ()
      in Exn.release result end)

  val _ = control "binary metadata preserves the first replay exception"
    (fn () =>
      let
        fun failure bytes = with_trace bytes (fn conf =>
          case Exn.capture GEN_SAT_PROVE_ONLY conf of
            Exn.Exn (HOL_ERR error) => SOME
              (Feedback.top_structure_of error,
               Feedback.top_function_of error,Feedback.message_of error)
          | _ => NONE)
        val early = [6,0,0]
        val padding = List.concat
          (List.tabulate (32768,fn _ => [128,129,0]))
      in
        case (failure early,failure (early @ padding @ [128])) of
          (SOME short,SOME long) => short=long
        | _ => false
      end)

  val _ = control "ordinary malformed traces retain checked failures"
    (fn () => List.all (fn bytes => with_trace bytes (fn conf =>
      ((GEN_SAT conf; false) handle HOL_ERR _ => true
        | Domain => true | Subscript => true)))
      [[], [128], [2,0], [0,0,0], [6,0,0]])

  (* A deterministic compact replay with a nonempty definition map.  The
     source atom is compound, but resolution must use its schematic name
     until the shared root context has been discharged. *)
  val _ = control "compact resolution discharges roots before expansion"
    (fn () => with_trace (roots @ forward) (fn _ =>
      let
        val x = mk_var ("sat_compact", bool)
        val atom = ``(p:bool) /\ q``
        val source = mk_conj (atom, mk_neg atom)
        val premise = ASSUME source
        val clauses = Array.fromList
          [(x, CONJUNCT1 premise), (mk_neg x, CONJUNCT2 premise)]
        val lfn = Redblackmap.insert
          (Redblackmap.mkDict Term.var_compare, x, atom)
        val sva = Array.fromList [T, x]
        val result = minisatParse.replayProof sva 2 "unused" minisatp 1
          clauses lfn (SOME trace)
      in case result of
          NONE => false
        | SOME th => checked (mk_neg source) (NOT_INTRO (DISCH source th))
      end))
  val _ = control "compact resolution projects an odd number of roots"
    (fn () => with_trace ([2,0,2,0,4,1,0,6,3,0,7,2,2,4,1,0]) (fn _ =>
      let
        val x = mk_var ("sat_left", bool)
        val y = mk_var ("sat_right", bool)
        val left = ``p /\ q``
        val right = ``r:bool``
        val source = list_mk_conj [mk_disj (left, right), mk_neg left,
                                  mk_neg right]
        val clauses = Array.fromList (ListPair.zip
          ([mk_disj (x, y), mk_neg x, mk_neg y], CONJUNCTS (ASSUME source)))
        val lfn = Redblackmap.insert (Redblackmap.insert
          (Redblackmap.mkDict Term.var_compare, x, left), y, right)
        val sva = Array.fromList [T, x, y]
        val result = HOLFlags.with_bflags
          [(minisatResolve.sat_profile_flag, true)]
          (minisatParse.replayProof sva 3 "unused" minisatp 2 clauses lfn)
          (SOME trace)
      in case result of
          NONE => false
        | SOME th =>
            checked (mk_neg source) (NOT_INTRO (DISCH source th))
      end))
  val _ = control "compact replay checks sparse, dense and repeated roots"
    (fn () =>
      let
        val x = mk_var ("sat_sparse",bool)
        val atom = ``p /\ q``
        val source = mk_conj (atom,mk_neg atom)
        val assumption = ASSUME source
        val pos = (x,CONJUNCT1 assumption)
        val neg = (mk_neg x,CONJUNCT2 assumption)
        val clauses = Array.tabulate (33,fn i => if i = 32 then neg else pos)
        val lfn = Redblackmap.insert
          (Redblackmap.mkDict Term.var_compare,x,atom)
        fun replay bytes action =
          with_trace bytes (fn _ => action (fn () =>
            minisatParse.replayProof (Array.fromList [T,x]) 33 "unused"
              minisatp 1 clauses lfn (SOME trace)))
        fun valid run =
          case run () of
              SOME th => checked (mk_neg source) (NOT_INTRO (DISCH source th))
            | NONE => false
        fun bad_index run =
          (run (); false)
          handle HOL_ERR e => Feedback.message_of e = "dualise0\n"
        val many_roots = List.concat (List.tabulate (131,fn _ => [2,0,0]))
      in replay [2,0,0,2,0,0,66,1,0,5,2,1,0] valid andalso
         replay (many_roots @ [66,1,0,5,2,1,0]) valid andalso
         replay [68,0,0] bad_index
      end)

  val _ = control "repeated root uses a replaced clause entry"
    (fn () =>
      let
        val p = mk_var ("p",bool)
        val q = mk_var ("q",bool)
        val premise = mk_conj (p,q)
        val clauses = Array.fromList [(p,ASSUME p)]
        val lfn = Redblackmap.mkDict Term.var_compare
        val results = Dynarray.array (2,TRUTH)
        val prepare = minisatResolve.cached_root_preparation lfn
          minisatResolve.empty_root_context clauses results
        val _ = prepare 0 0
        val _ = Array.update (clauses,0,(p,CONJUNCT1 (ASSUME premise)))
        val _ = prepare 0 1
        val first = Dynarray.sub (results,0)
        val second = Dynarray.sub (results,1)
      in concl first ~~ F andalso concl second ~~ F andalso
         HOLset.member (hypset first,p) andalso
         HOLset.member (hypset second,premise) andalso
         not (HOLset.member (hypset second,p))
      end)

  val _ = control "proof-only file input with sparse DIMACS numbers"
    (fn () =>
      let
        val input = OS.FileSys.tmpName ()
        fun put text =
          let val out = TextIO.openOut input
          in TextIO.output (out, text); TextIO.closeOut out end
        val result = Exn.capture (fn () =>
          let
            val _ = put "p cnf 11 2\n11 0\n-11"
            val problem = dimacsTools.readDimacs input
            val conf = set_infile input (internal base_config)
            val _ = checked (mk_neg problem) (GEN_SAT_PROVE_ONLY conf)
              orelse raise Fail "DIMACS endpoint"
            val _ = with_trace [2,20,0,4,21,0,5,22,1,0] (fn trace_conf =>
              let val proof = valOf (get_proof trace_conf)
              in checked (mk_neg problem) (GEN_SAT (set_proof proof conf))
              end)
              orelse raise Fail "DIMACS certificate endpoint"
            val _ = put "p cnf 11 1\n11 0\n"
          in sat_only conf end) ()
        val _ = OS.FileSys.remove input
      in Exn.release result end)

  val _ = control "DIMACS output preserves numbering across write batches"
    (fn () =>
      let
        open dimacsTools
        val path = OS.FileSys.tmpName ()
        val x = mk_var ("sat_x",bool)
        val y = mk_var ("sat_y",bool)
        val short = mk_disj (x,mk_neg y)
        val wide_tail = list_mk_disj
          (List.tabulate (2198,fn i => if i mod 2 = 0 then x else mk_neg y))
        val wide = mk_disj (short,wide_tail)
        val clauses = Array.fromList [short,wide]
        fun contents path =
          let val input = TextIO.openIn path
          in with_cleanup (fn () => TextIO.closeIn input)
               TextIO.inputAll input end
      in with_cleanup (fn () => clean_files [path]) (fn () =>
           let
             val (tmp,_,_,_) = termToDimacsFile (SOME path) 2 2 clauses
             val _ = clean_files [tmp]
             fun expected path =
               "c File " ^ path ^ " generated by HolSatLib\nc\np cnf 2 2\n" ^
               "2 -1 \n0\n" ^ String.concat (List.tabulate (1100,fn _ =>
                 "2 -1 ")) ^ "\n0\n"
             val parsed = readDimacs path
             val (parsed_short,parsed_wide) = dest_conj parsed
             val (_,short_neg) = dest_disj parsed_short
             val (wide_neg,_) = dest_disj (snd (dest_disj parsed_wide))
             val expected_term = subst
               [x |-> intToPrefixedLiteral 2,y |-> intToPrefixedLiteral 1]
               (mk_conj (short,mk_disj (x,mk_disj (mk_neg y,wide_tail))))
             val rejected =
               (case Exn.capture (termToDimacsFile (SOME path) 1 2)
                                  clauses of
                    Exn.Exn Subscript => true
                  | _ => false)
             val roots = Array.tabulate (Array.length clauses,fn i =>
               let val clause = Array.sub (clauses,i)
               in (clause,ASSUME clause) end)
             fun streamed (tmp,generated,sva) =
               with_cleanup (fn () => clean_files [tmp,generated])
                 (fn () => contents generated = expected generated andalso
                           lookup_sat_num sva 1 ~~ y andalso
                           lookup_sat_num sva 2 ~~ x) ()
             val (tmp,generated,sva,_) =
               generateDimacs (SOME 2) T (SOME roots) (SOME 2)
             val both = streamed (tmp,generated,sva)
             val reverse = streamed (write_dimacs_clauses 2 roots)
           in rejected andalso contents path = expected path andalso
              parsed ~~ expected_term andalso
              Portable.pointer_eq (short_neg,wide_neg) andalso
              both andalso reverse
           end) ()
      end)

  val _ = control "DIMACS spellings survive collisions and sign changes"
    (fn () =>
      let
        open dimacsTools
        val n = 4097
        fun variable i = mk_var ("dimacs_" ^ Int.toString i,bool)
        val first = variable 1
        val last = variable n
        val tail = list_mk_disj [mk_neg first,last,first,mk_neg last]
        val roots = Array.tabulate (n+1,fn i =>
          let val term = if i = n then tail else variable (i+1)
          in (term,ASSUME term) end)
        val (tmp,path,sva) = write_dimacs_clauses n roots
      in with_cleanup (fn () => clean_files [tmp,path]) (fn () =>
           let val text = Portable.bracket (fn () => TextIO.openIn path)
                 TextIO.closeIn TextIO.inputAll
           in String.isSuffix "4097 \n0\n-1 4097 1 -4097 \n0\n" text andalso
              lookup_sat_num sva 1 ~~ first andalso
              lookup_sat_num sva n ~~ last
           end) ()
      end)

  val _ = control "DIMACS reader preserves clause order and association"
    (fn () =>
      let
        open dimacsTools
        val path = OS.FileSys.tmpName ()
        fun put text =
          let val out = TextIO.openOut path
          in with_cleanup (fn () => TextIO.closeOut out)
               (fn () => TextIO.output (out,text)) () end
        val expected = mk_conj (intToPrefixedLiteral 2,
          mk_conj (intToPrefixedLiteral (~3),intToPrefixedLiteral 1))
      in with_cleanup (fn () => clean_files [path]) (fn () =>
           let val _ = put "p cnf 3 3\n2 0\n-3 0\n1 0\n"
               val (numbered,_,_) = genReadDimacs path
               val plain = readDimacs path
               val _ = put "p cnf 0 0\n"
               val empty =
                 (readDimacs path; false) handle readDimacsError => true
           in numbered ~~ expected andalso plain ~~ expected andalso empty
           end) ()
      end)

  val _ = control "DIMACS file and stream scans agree across blocks"
    (fn () =>
      let
        open dimacsTools
        val path = OS.FileSys.tmpName ()
        val header = "c signs and padding\np cnf 123 2\n"
        val spaces = CharVector.tabulate (65536,fn _ => #" ")
        fun check split =
          let
            val padding = String.extract (spaces,size header + split,NONE)
            val text = header ^ padding ^ "-123\t+2 0\r\n~3 00000000001 0"
            val _ = Portable.bracket (fn () => TextIO.openOut path)
              TextIO.closeOut (fn out => TextIO.output (out,text))
            val SOME (terms,_,_) = Portable.bracket
              (fn () => TextIO.openIn path) TextIO.closeIn
              (TextIO.scanStream readTerms)
            val (mapped,_,_) = genReadDimacs path
            val (plain,count,_) = readDimacsWithCount path
            val expected = mk_conj (buildClause [2,~123],buildClause [1,~3])
          in count = 4 andalso mapped ~~ expected andalso plain ~~ expected
             andalso ListPair.allEq (op ~~) (rev terms,strip_conj expected)
          end
      in with_cleanup (fn () => clean_files [path])
           (List.all check) [0,1,2,3,4]
      end)

  val _ = control "ordinary DIMACS endpoints and caller-owned files"
    (fn () =>
      let val input = OS.FileSys.tmpName ()
          val output = input ^ "." ^ getSolverName minisatp
          fun put text =
            let val out = TextIO.openOut input
            in dimacsTools.with_cleanup (fn () => TextIO.closeOut out)
                 (fn () => TextIO.output (out,text)) () end
          fun exists () = OS.FileSys.access (input,[])
      in dimacsTools.with_cleanup
        (fn () => dimacsTools.clean_files
          [input,output,output^".proof",output^".stats"])
        (fn () =>
          let val _ = put "p cnf 11 2\n11 0\n-11 0\n"
              val problem = dimacsTools.readDimacs input
              val conf = set_infile input base_config
              val external =
                if OS.FileSys.access (getSolverExe minisatp,
                                      [OS.FileSys.A_EXEC]) then
                  checked (mk_neg problem) (GEN_SAT conf) andalso exists ()
                else true
              val fallback = model (internal conf) problem andalso exists ()
              val _ = put "p cnf 11 1\n11 0\n"
              val sat = dimacsTools.readDimacs input
          in external andalso fallback andalso
             model (internal conf) sat andalso exists () end) ()
      end)

  (* Ordinary entries deliberately retain the historical explicit-CNF
     polarity/model contract; the proof-only entry is not a replacement. *)
  val _ = control "ordinary constant CNF keeps the zero-variable shortcut"
    (fn () => List.all (fn oracle =>
      let fun conf tm = set_flag_is_proved (not oracle) (config tm)
          fun falsity tm =
            (GEN_SAT (conf tm); false) handle SAT_cex th =>
              checked (mk_neg tm) th
      in checked T (GEN_SAT (conf T)) andalso falsity F andalso
         checked ``T /\ T`` (GEN_SAT (conf ``T /\ T``)) andalso
         falsity ``T /\ F`` end) [false,true])

  val _ = control "ordinary compound CNF external and fallback contracts"
    (fn () =>
      let val unsat = ``(P:bool->bool) T /\ ~P T /\ P F /\ ~P F``
          val sat = ``(P:bool->bool) T /\ ~P F``
          val atom_goal = ``((P:bool->bool) T /\ P F) ==> P F``
          val atom_bad = ``(P:bool->bool) T \/ P F``
          fun legacy_compound tm =
            ((GEN_SAT (internal (set_term tm base_config)); false)
             handle HOL_ERR e =>
               Feedback.top_structure_of e = "Term" andalso
               Feedback.top_function_of e = "dest_const" andalso
               Feedback.message_of e = "not a const")
      in (if OS.FileSys.access (getSolverExe minisatp,
                                 [OS.FileSys.A_EXEC]) then
            checked (mk_neg unsat) (GEN_SAT (config unsat)) andalso
            ((GEN_SAT (config sat); false) handle UNCHANGED => true)
          else true) andalso
         legacy_compound atom_goal andalso legacy_compound atom_bad andalso
         (* Legacy fallback proves the positive CNF, hence a refutable CNF
            raises a checked counterexample, not a refutation theorem. *)
         model (internal (config cnf)) cnf andalso
         checked valid (GEN_SAT (internal (set_flag_is_proved false
                                   (set_term valid base_config))))
      end)

  val _ = control "compact malformed pivot preserves the old diagnostic"
    (fn () => with_trace (roots @ [5,20,1,0]) (fn _ =>
      let val x = mk_var ("sat_diagnostic", bool)
          val atom = ``p /\ q``
          val source = mk_conj (atom, mk_neg atom)
          val premise = ASSUME source
          val clauses = Array.fromList
            [(x, CONJUNCT1 premise), (mk_neg x, CONJUNCT2 premise)]
          val lfn = Redblackmap.insert
            (Redblackmap.mkDict Term.var_compare, x, atom)
      in (minisatParse.replayProof (Array.fromList [T,x]) 2 "unused"
            minisatp 1 clauses lfn (SOME trace); false)
         handle HOL_ERR e => Feedback.message_of e = "mk_sat_var10\n"
      end))

  val _ = control "ordinary false obligations are never certified"
    (fn () => List.all (fn bytes => with_trace bytes (fn conf =>
      (GEN_SAT (set_term ``p /\ q`` conf); false)
      handle HOL_ERR _ => true | Domain => true | Subscript => true
           | SAT_cex _ => true))
      [[2,0,0], roots, roots @ forward, roots @ backward])
  val _ = if not (OS.FileSys.access (getSolverExe minisatp,
                                     [OS.FileSys.A_EXEC])) then () else
    let
      val _ = control "external checked SAT/UNSAT and proof-only SAT"
        (fn () =>
          checked valid (SAT_PROVE valid) andalso
          model (set_term invalid base_config) invalid andalso
          sat_only (config compound))
      val _ = control "external oracle SAT/UNSAT stays distinct from checked"
        (fn () =>
          let fun oracle th =
                let val (names, axioms) = Tag.dest_tag (tag th)
                in null (hyp th) andalso null axioms andalso
                   List.exists (fn s => s = "HolSatLib") names end
              val th = SAT_ORACLE valid
              val sat = (SAT_ORACLE invalid; false) handle SAT_cex th =>
                oracle th andalso snd (dest_imp (concl th)) ~~ mk_neg invalid
          in concl th ~~ valid andalso oracle th andalso sat end)
    in () end
in
  val _ = ()
end

(* After the command, SatProcess's supervisor shell stays alive to pin its
   process group until HOL's cleanup kills the group.  If HOL dies while the
   command runs, no cleanup comes: the supervisor must exit by itself once
   the command ends.  A child HOL records its PID and the supervisor's ($PPID
   of the command) and is killed mid-command; the command ends only once the
   test has killed the child (or after 60 s). *)
val _ = if not Systeml.isUnix then () else
let
  val _ = tprint "SatProcess supervisor exits when HOL dies mid-command"
  val base = OS.FileSys.tmpName ()
  val (script,pids,partial,release) =
    (base ^ ".sml",base ^ ".pids",base ^ ".tmp",base ^ ".go")
  fun sh path = String.toString (Systeml.protect path)
  val out = TextIO.openOut script
  val _ = TextIO.output (out,String.concat
    ["load \"SatProcess\";\n",
     "val pid = SysWord.fmt StringCvt.DEC\n",
     "  (Posix.Process.pidToWord (Posix.ProcEnv.getpid ()));\n",
     "val _ = SatProcess.system (\"echo \" ^ pid ^ \" $PPID > ",sh partial,
     " && mv ",sh partial," ",sh pids," && i=0 && while [ ! -e ",sh release,
     " ] && [ $i -lt 600 ]; do sleep 0.1; i=$((i+1)); done\");\n"])
  val _ = TextIO.closeOut out
  val hol = Systeml.protect (OS.Path.concat (Globals.HOLDIR,"bin/hol"))
  fun poll tenths ready = ready () orelse
    (tenths > 0 andalso
     (OS.Process.sleep (Time.fromMilliseconds 100); poll (tenths-1) ready))
  fun pid s = Posix.Process.wordToPid (SysWord.fromInt (valOf
    (Int.fromString s)))
  fun signal target s = Posix.Process.kill (target,s)
  (* An exited supervisor may stay a zombie until its new parent reaps it:
     only an existing, non-zombie process is alive.  Where /proc exists, read
     the state there: ps may be missing (e.g. in containers). *)
  fun alive process =
    if (OS.FileSys.isDir "/proc/self" handle OS.SysErr _ => false) then
      (let val input = TextIO.openIn ("/proc/" ^ process ^ "/stat")
          val text = TextIO.inputAll input before TextIO.closeIn input
          (* The state follows the parenthesised command name. *)
          val (_,state) = Substring.splitr (fn c => c <> #")")
            (Substring.full text)
      in not (String.isPrefix " Z" (Substring.string state)) end
       handle IO.Io _ => false)
    else OS.Process.isSuccess (OS.Process.system
      ("ps -o stat= -p " ^ process ^ " | grep -qv Z"))
  fun failure () =
    let
      (* --bare (hol.state0): the default heap is built after HolSat. *)
      val _ = OS.Process.system
        (hol ^ " run --bare " ^ Systeml.protect script ^
         " </dev/null >/dev/null 2>&1 &")
      val text = if not (poll 600 (fn () => OS.FileSys.access (pids,[])))
        then "" else
        let val input = TextIO.openIn pids
        in TextIO.inputAll input before TextIO.closeIn input end
    in
      case String.tokens Char.isSpace text of
        [child,supervisor] =>
          let
            val _ = signal (Posix.Process.K_PROC (pid child))
              Posix.Signal.kill handle OS.SysErr _ => ()
            val _ = TextIO.closeOut (TextIO.openOut release)
            val gone = poll 300 (fn () => not (alive supervisor))
          in
            if gone then NONE
            else ((signal (Posix.Process.K_GROUP (pid supervisor))
                     Posix.Signal.kill handle OS.SysErr _ => ());
                  SOME "supervisor outlived the killed HOL process")
          end
      | _ => SOME ("child HOL recorded no PIDs: \"" ^ text ^ "\"")
    end
  val result = failure ()
  val _ = List.app (fn path => OS.FileSys.remove path
    handle OS.SysErr _ => ()) [base,script,pids,partial,release]
in
  case result of NONE => OK () | SOME message => die message
end

val _ = if not Systeml.isUnix then () else
  (tprint "SatProcess preserves shell exit codes";
   if List.all (fn code =>
        SatProcess.system_code ("exit " ^ Int.toString code) = code)
        [0,1,2,3,101,255]
   then OK () else die "the reported exit code differs")

(* The command must get the signal state of a program started from a shell:
   Poly/ML blocks almost every signal in ML threads and ignores SIGPIPE, and
   a solver inheriting that ignores the signals sent to stop it.  A shell
   the command starts sends itself the signal and reports success if it
   survives; the command's own shell reports how it ended, so it keeps
   that report out of the test's output.  ulimit -c 0 stops SIGXCPU from
   dumping core.  Signal 0 only checks that the shell exists, so that case
   must succeed: a command that fails to start fails the test.  Where
   /bin/sh is dash, which empties its mask at startup, the cases check only
   the dispositions. *)
fun signal_survived signal = OS.Process.isSuccess (SatProcess.system
  ("exec 2>/dev/null; ulimit -c 0; /bin/sh -c 'kill -" ^ signal ^
   " $$; exit 0'; exit $?"))
val _ = if not Systeml.isUnix then () else
  (tprint "SatProcess command survives kill -0";
   if signal_survived "0" then OK () else die "the command failed";
   List.app (fn signal =>
     (tprint ("SatProcess command is not blocking or ignoring SIG" ^ signal);
      if signal_survived signal
      then die "the command survived the signal" else OK ()))
   ["PIPE","TERM","INT","XCPU"])
