signature HM_Progress =
sig

  val init : (string -> unit) -> 'a HM_DepGraph.t -> unit
  val note_pending : 'a HM_DepGraph.t -> 'a HM_DepGraph.nodeInfo -> unit
  val note_completion : 'a HM_DepGraph.t -> HM_DepGraph.node list ->
                        string option

end
