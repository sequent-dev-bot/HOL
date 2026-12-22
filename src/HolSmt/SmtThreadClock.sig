(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtThreadClock =
sig

  (* A clock of the CPU time one thread uses.  Linux reports a thread's
     CPU time in /proc/<pid>/task/<tid>/stat; where that file can't be
     read (macOS has no /proc), the clock reads the lesser of the wall time
     and the process's CPU time. *)
  type clock

  (* [start ()] starts a clock of the calling thread's CPU time. *)
  val start : unit -> clock

  (* [seconds clock] is the CPU seconds the clock's thread has used since
     the clock started, to a tick; any thread may read it. *)
  val seconds : clock -> real

  (* the resolution of a thread's clock, in seconds *)
  val tick : real

  (* [apply_within_budget budget f x] is [f x], run on the calling thread,
     stopped with Timeout.TIMEOUT (the wall time passed) once that thread
     has used [budget] of CPU time, or 20 times [budget] of
     wall time has passed; a non-positive budget raises it before [f]
     runs.  A call that reached its limit raises TIMEOUT even if [f]
     returned or failed meanwhile.  An interrupt it didn't send (an outer
     limit's) is passed on. *)
  val apply_within_budget : Time.time -> ('a -> 'b) -> 'a -> 'b

  (* As apply_within_budget, with a checkpoint scoped to this work. It
     raises Interrupt after this deadline has fired, including if an
     opaque worker caught the original delivery. *)
  val apply_within_budget_checking :
    Time.time -> ((unit -> unit) -> 'a -> 'b) -> 'a -> 'b

end
