signature InterruptibleProcess =
sig
  (* On Unix with Poly/ML and /dev/fd access to the launcher's pipes, stop
     the shell command's process group and reap HOL's child on return or
     interrupt. Otherwise run the command with Systeml.system_ps. *)
  val system : string -> OS.Process.status
end
