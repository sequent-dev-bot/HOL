(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtReplayCanonGraph =
sig
  type graph_schema
  type graph_conversion

  (* Closed checked operator schema. Type instantiation precedes this call;
     actual operands are graph references, never inserted expanded terms.
     Local binder work belongs to the existing bounded proof adapter. *)
  val checked_graph_schema : SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    {theorem : Thm.thm, holes : Term.term list,
     operands : SmtReplayGraph.node list, template_limit : int} -> graph_schema
  val graph_schema_source : graph_schema -> SmtReplayGraph.node
  val graph_schema_result : graph_schema -> SmtReplayGraph.node
  (* One actual checked schema step. Operand holes retain their exact IDs;
     ancestor applications are not recursively rebuilt in a child Scope. *)
  val graph_schema_leaf : SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    graph_schema -> graph_conversion

  (* A root-only Boolean schema is already a closed compact proof. Realize
     it with one INST, without unused operand-interior definitions. NONE
     retains the ordinary assembler for other recipes or annotations. *)
  (* Completed binder-free typed root law. The entire compact theorem's
     Type portfolio is bounded before its single final operand insertion.
     Oversized Types decline to the ordinary compact block assembler. *)
  val realize_typed_root_schema : SmtReplayGraph.graph ->
    int -> graph_conversion -> Thm.thm option
  val realize_boolean_root_schema : SmtReplayGraph.graph ->
    SmtReplayGraph.scope -> graph_conversion -> Thm.thm option

  (* Discover postorder rewrites, retain successful checked schemas and
     detect expansion cycles. Cache keys and constructor matching use IDs.
     Abstractions remain completed atoms; no binder is opened here. *)
  val graph_conversion : SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    bool -> (SmtReplayGraph.node -> graph_schema option) ->
    SmtReplayGraph.node -> graph_conversion
  (* Schemas and bounded local binder conversions share one discovery.
     All successful leaves and their dependencies survive until freeze. *)
  val graph_conversion_with_schema_leaves : SmtReplayGraph.graph ->
    SmtReplayGraph.scope ->
    {propose : SmtReplayGraph.node -> graph_schema option,
     pre_propose : SmtReplayGraph.node -> graph_schema option,
     local_conversion : SmtReplayGraph.node ->
       SmtReplayProof.closed_conversion option} ->
    SmtReplayGraph.node -> graph_conversion
  val graph_conversions : graph_conversion ->
    SmtReplayProof.closed_conversion list
  (* Opaque checked recipe composition: no expanded parent theorem. *)
  val graph_identity : SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    SmtReplayGraph.node -> graph_conversion
  val graph_application : SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    {source : SmtReplayGraph.node,left : graph_conversion,
     right : graph_conversion} -> graph_conversion
  val graph_sequence : SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    {first : graph_conversion,second : graph_conversion} -> graph_conversion
  val graph_source : graph_conversion -> SmtReplayGraph.node
  val graph_result : graph_conversion -> SmtReplayGraph.node
  val graph_equality : graph_conversion -> SmtReplayGraph.node
  val graph_roots : graph_conversion -> SmtReplayGraph.node list

  (* Freeze all graph_roots before assembly. The result proves the compact
     named equality node, ready for the block's one closed realization. *)
  (* Word adapter: finite recipes compose the complete named Hyp once;
     composed recipes reuse the existing named composer. *)
  val graph_assemble_named : SmtReplayGraph.graph -> SmtReplayProof.block ->
    graph_conversion -> SmtReplayProof.edge
  val graph_assemble : SmtReplayGraph.graph -> SmtReplayProof.block ->
    graph_conversion -> SmtReplayProof.edge

end
