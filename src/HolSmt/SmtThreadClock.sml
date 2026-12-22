(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtThreadClock :> SmtThreadClock =
struct

(* Linux reports a thread's CPU time in /proc/<pid>/task/<tid>/stat,
   fields 14 and 15 (utime and stime), in ticks of USER_HZ, which is 100
   on most ports (Alpha's is 1024); a thread finds its own file through
   the /proc/thread-self link.  A thread cannot use more CPU time than the
   wall time that passes, so a reading ahead of the wall clock shows
   another tick rate, and the clock then takes the process's.  The
   process's CPU time is no measure of one thread's: garbage collection
   and other threads compute beside it. *)
fun stat_file () =
  SOME ("/proc/" ^ OS.FileSys.readLink "/proc/thread-self" ^ "/stat")
  handle OS.SysErr _ => NONE

fun unreadable file cause =
  raise IO.Io {name = file, function = "stat_ticks", cause = cause}

(* A thread may read its own stat file while a timeout may interrupt it:
   interrupts are deferred while the file is open, so that the interrupt
   cannot leave it open. *)
fun read_closed file =
  let
    val saved = Thread.getAttributes ()
    val _ = Thread.setAttributes
              [Thread.InterruptState Thread.InterruptDefer]
    fun read () =
      let
        val stream = TextIO.openIn file
        val text = TextIO.inputAll stream
          handle e => (TextIO.closeIn stream; raise e)
      in
        TextIO.closeIn stream; text
      end
    val result = Exn.capture read ()
  in
    Thread.setAttributes saved; Exn.release result
  end

(* the thread's CPU time, utime + stime, in clock ticks *)
fun stat_ticks file =
  let
    val text = read_closed file
    (* Field 2 may contain spaces and parentheses. Start after the last
       closing parenthesis, and skip fields 3 through 13. *)
    val rest = Substring.taker (fn c => c <> #")") (Substring.full text)
    fun next fields =
      Substring.splitl (not o Char.isSpace)
        (Substring.dropl Char.isSpace fields)
    fun skip 0 fields = fields
      | skip n fields = skip (n - 1) (#2 (next fields))
    fun field token = valOf (Int.fromString (Substring.string token))
    val (utime, rest) = next (skip 11 rest)
    val (stime, _) = next rest
  in
    field utime + field stime
  end
  (* A record that can't be parsed, or a read that fails with a system
     error, is an unreadable file, and the clock takes the process's. *)
  handle e as OS.SysErr _ => unreadable file e
       | e as Option => unreadable file e

val tick = 0.01

datatype source = Stat of string * int | Process

type clock = {started : Time.time, process : Timer.cpu_timer,
              source : source ref}

(* The wall clock starts before the first reading of the ticks and is read
   after each later one, so that it spans at least the time they do.  Linux
   truncates utime and stime to ticks separately, so their sum lags the
   thread's CPU time by up to two ticks, and a reading at 100 ticks a
   second is then never more than two ticks ahead. *)
fun start () =
  let
    val file = stat_file ()
    val started = Time.now ()
    val process = Timer.startCPUTimer ()
    val source =
      case file of
          SOME name => (Stat (name, stat_ticks name) handle IO.Io _ => Process)
        | NONE => Process
  in
    {started = started, process = process, source = ref source}
  end

fun seconds ({started, process, source} : clock) =
  let
    fun wall () = Time.toReal (Time.- (Time.now (), started))
    fun process_seconds () =
      let val {usr, sys} = Timer.checkCPUTimer process in
        Real.min (Time.toReal usr + Time.toReal sys, wall ())
      end
  in
    case !source of
        (* ticks subtracted, then divided, so that a whole number of them
           is the nearest real to its decimal: 50 ticks are 0.5 *)
        Stat (file, ticks) =>
          (let val reading = real (stat_ticks file - ticks) / 100.0 in
             if reading > wall () + 2.0 * tick
             then (source := Process; process_seconds ())
             else reading
           end
           (* a read that fails takes the process clock for this reading
              only *)
           handle IO.Io _ => process_seconds ())
      | Process => process_seconds ()
  end

(* [apply_within_budget budget work argument] runs [work argument] on the
   calling thread, as Timeout.apply does, but stops it with TIMEOUT once
   that thread has used [budget] of CPU time, so that the work gets its
   budget of computation on a loaded machine too.  Work that uses no CPU
   (blocked on a lock, say) is stopped after [backstop_factor] times
   [budget] of wall time, or never when that is past the largest time Time
   can hold.

   A watcher thread reads the caller's clock in wall slices of the CPU
   budget left and interrupts the caller at most once, deciding under
   [lock] against the caller having finished; the caller marks itself
   finished with interrupts deferred, so no interrupt lands after the
   call returns.  As in Timeout.apply, an interrupt this call didn't
   send (an outer deadline's) is passed on, not turned into TIMEOUT.  A
   call whose watcher fired raises TIMEOUT whatever the work did: Poly/ML
   merges pending interrupts, so a nested call that fired too may have
   taken this call's interrupt as its own.
   The watcher is a thread of its own rather than an Event_Timer
   request because a timer event cannot request another: the timer runs
   its events under the lock [Event_Timer.request] takes.

   A non-positive budget raises TIMEOUT up front, since the work could
   otherwise beat an already-spent budget. *)
val backstop_factor = 20.0

datatype watch = Watching | Fired | Finished

fun apply_guard budget expired work argument =
  if Time.<= (budget, Time.zeroTime) then raise Timeout.TIMEOUT budget
  else
    Thread_Attributes.with_attributes Thread_Attributes.no_interrupts
      (fn caller_attributes =>
        let
          val caller = Thread.self ()
          val started = Time.now ()
          val limit = Time.toReal budget
          val backstop =
            SOME (Time.+ (started, Time.fromReal (backstop_factor * limit)))
            handle Time.Time => NONE
          fun reached now =
            case backstop of SOME b => Time.>= (now, b) | NONE => false
          val clock = start ()
          val lock = Mutex.mutex ()
          val wake = ConditionVar.conditionVar ()
          val state = ref Watching
          (* with [lock] held *)
          fun watch () =
            if !state <> Watching then ()
            else
              let
                val left = limit - seconds clock
                val now = Time.now ()
              in
                if left <= 0.0 orelse reached now then
                  (state := Fired;
                   Option.app (fn flag => Sref.update flag (fn _ => true))
                     expired;
                   Standard_Thread.interrupt_unsynchronized caller)
                else
                  let
                    (* at least a tick, the clock's resolution *)
                    val slice = Time.+ (now, Time.fromReal
                      (Real.max (left, tick)))
                  in
                    ignore (ConditionVar.waitUntil (wake, lock,
                      case backstop of
                          SOME b => if Time.< (slice, b) then slice else b
                        | NONE => slice));
                    watch ()
                  end
              end
          fun watcher () = (Mutex.lock lock; watch (); Mutex.unlock lock)
          val _ = Thread.fork (watcher,
                    [Thread.InterruptState Thread.InterruptDefer])
          val result =
            Exn.capture (fn () =>
              Thread_Attributes.with_attributes caller_attributes
                (fn _ => work argument)) ()
          val _ = Mutex.lock lock
          (* after the watcher's last decision, so that a TIMEOUT it sent
             at the backstop reports at least the backstop *)
          val stop = Time.now ()
          val fired = !state = Fired
          (* the caller checks the limit too, so that work that reached it
             before the watcher's next reading stops all the same *)
          val spent = seconds clock >= limit orelse reached stop
          val _ = state := Finished
          val _ = ConditionVar.signal wake
          val _ = Mutex.unlock lock
          val test = Exn.capture Thread_Attributes.expose_interrupt ()
          (* an interrupt the watcher didn't send is an outer limit's *)
          val interrupted =
            Exn.is_interrupt_exn result orelse Exn.is_interrupt_exn test
        in
          if fired orelse (spent andalso not interrupted)
          then raise Timeout.TIMEOUT (Time.- (stop, started))
          else (Exn.release test; Exn.release result)
        end)

fun apply_within_budget budget work =
  apply_guard budget NONE work

fun apply_within_budget_checking budget work argument =
  let
    val expired = Sref.new false
    fun check () = if Sref.value expired then raise Interrupt else ()
  in
    apply_guard budget (SOME expired) (fn x => work check x) argument
  end

end
