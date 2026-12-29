open HolKernel Parse boolLib SOSLib testutils

fun running pid =
    case Posix.Process.fromStatus (OS.Process.system
           ("ps -A -o pid= -o stat= | awk -v self=$$ -v pid=" ^
            Int.toString pid ^ " '$1 == self { seen = 1 } " ^
            "$1 == pid && $2 !~ /^Z/ { live = 1 } " ^
            "END { exit seen ? !live : 2 }'")) of
        Posix.Process.W_EXITED => true
      | Posix.Process.W_EXITSTATUS 0w1 => false
      | _ => raise Fail "ps did not list the processes"

fun check () =
    let
      val goal = ``!x y:real. x >= &5 /\ y >= &5 ==> x * y >= &25``
      val outcome = Exn.capture (Timeout.apply (Time.fromSeconds 10) REAL_SOS)
                                goal
      val file = valOf (OS.Process.getEnv "CSDP_PIDFILE")
      val pid =
          case Portable.bracket (fn () => TextIO.openIn file) TextIO.closeIn
                                (Int.fromString o TextIO.inputAll) of
              SOME pid => pid
            | NONE => raise Fail "CSDP did not start before interruption"
      val deadline = Time.now () + Time.fromSeconds 2
      fun stopped () =
          not (running pid) orelse
          (Time.now () < deadline andalso
           (OS.Process.sleep (Time.fromMilliseconds 20); stopped ()))
    in
      if stopped () then ()
      else
        let
          open Posix.Process
          val () = kill (K_PROC (wordToPid (SysWord.fromInt pid)),
                         Posix.Signal.kill) handle OS.SysErr _ => ()
        in raise Fail "CSDP survived interruption" end;
      case outcome of
          Exn.Exn (Timeout.TIMEOUT _) => ()
        | Exn.Exn e => Exn.reraise e
        | Exn.Res _ => raise Fail "REAL_SOS returned a theorem"
    end

val _ =
    if Systeml.isUnix then
      (tprint "Interrupting REAL_SOS stops CSDP";
       (check (); OK ()) handle e => die (Feedback.exn_to_string e))
    else ()
