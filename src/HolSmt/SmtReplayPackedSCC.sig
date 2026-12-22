(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtReplayPackedSCC =
sig
  type request =
    {scope : SmtReplayGraph.scope,allocated : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list,needed : SmtReplayGraph.node list,
     roots : SmtReplayGraph.node list,preserved : SmtReplayGraph.node list,
     laws : (SmtReplayGraph.node * Thm.thm) list,
     admission : {metric : SmtReplayGraph.metric,limit : int,
                  check_type : Type.hol_type -> unit}}
  datatype outcome = Resolved of
    {resolution : SmtReplayResolve.resolution,
     images : (int * Thm.thm) list,
     assignments : SmtReplayDefinitionEnvironment.definition list}
    | RequiresWitness of SmtReplayDefinitionEnvironment.selection
    | UnificationRefused of SmtReplayUnify.failure
    | ResolutionRefused of SmtReplayResolve.failure
  (* Only the caller's actual compact needed Hyp may select this route.
     Original ordered Sources, including duplicates, remain unchanged DATA.
     An eligible packed family needs a real independent anchor outside its
     SCC and every original per-bit equation. No metadata is a theorem. *)
  val resolve : SmtReplayGraph.graph ->
    request -> outcome
  (* Required Z3 discharge. Recover only a certified unfolded-size refusal.
     The caller retains that refusal until native discharge succeeds. *)
  val resolve_replay : SmtReplayGraph.graph -> request -> outcome * exn option
end
