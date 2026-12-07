signature blastReconstruct =
sig
  include Abbrev

  type claset = clasetLib.claset
  type proof = blastSearch.proof

  (* Reconstruction executes the recorded tableau script left-to-right on a
     typed classical-engine node, then grounds the closed node and replays
     it in the kernel.  NONE when no engine alternative of the script
     replays. *)
  val reconstructWith :
    Context.t -> claset -> goal -> proof ->
    (goal list * validation) option
end
