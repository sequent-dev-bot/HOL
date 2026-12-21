signature HM_Progress =
sig

  val init : (string -> unit) -> int -> unit
  val note_completion : 'a HM_DepGraph.t -> HM_DepGraph.node list ->
                        string option

end
