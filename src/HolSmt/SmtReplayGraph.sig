(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtReplayGraph =
sig
  type graph
  eqtype node
  eqtype scope
  datatype variable_kind = RigidSource | SolverFlexible | Generated | Bound
  datatype view =
      Variable of variable_kind * Term.term
    | Constant of KernelSig.kernelid
    | Application of node * node
    | OpaqueRetained
    | AdmittedBinder of {binder : node, body : node, frame : scope}
  datatype metric = RawNodes | BinderInclusiveNodes
  type source = {node : node, original : Term.term, bridge : Thm.thm}
  (* Recorded syntax views are constructed inside this graph, including
     application recipes. Discovery may call existing binder primitives;
     this operation is not whole-packet early resource admission. *)
  val record_opened_view : graph -> scope -> int -> node -> source
  val cached_opened_view : graph -> scope -> node -> source
  (* First admitted exact source occurrence and its checked origin bridge. *)
  val source_anchor : graph -> node -> source option

  val new : unit -> graph
  val root_scope : graph -> scope
  (* Close lexical/proof lifetimes without deleting admitted binder metadata.
     A closed scope is not visible from any scope. *)
  val close_scope : graph -> scope -> unit
  val scope_visible : graph -> scope -> scope -> bool
  (* Each binding maps a typed variable to its interpretation in this frame.
     The parent and every bound node must belong to this graph. *)
  val new_scope : graph -> scope -> (Term.term * node) list -> scope
  val node_id : node -> int
  val scope_id : scope -> int
  val node_scope : graph -> node -> scope
  val type_id : graph -> node -> int
  val type_of : graph -> node -> Type.hol_type
  val representative : graph -> node -> Term.term
  val view : graph -> node -> view
  val variable : graph -> scope -> variable_kind -> Term.term -> node
  (* Parser binder: preserve lexical lookup separately from fresh HOL name. *)
  val fresh_bound_variable : graph -> scope -> Term.term -> node
  (* Parser-private solver declaration: keep the lexical term in the parser
     namespace and use this fresh representative for the owned node. *)
  val fresh_flexible_variable : graph -> scope -> Term.term -> node
  val constant : graph -> scope -> Term.term -> node
  (* Typed declaration identity, independent of lexical aliases. Interns
     only Type metadata, without creating a variable or reserving its name. *)
  val declaration_variable_key : graph -> scope -> Term.term -> string * int
  (* Resolve environments without claiming an alpha source bridge. *)
  val resolve_variable : graph -> scope -> Term.term -> node
  (* Lexical aliases retain their owned kind; a declaration is the checked
     default when this name has no binding in the active environment. *)
  val resolve_reference : graph -> scope -> Term.term -> node -> node
  val application : graph -> scope -> node * node -> node

  (* The caller owns application/closure admission. This imports exposed
     application nodes up to its existing DAG contract and retains binders
     opaquely. Incomplete imports raise HOL_ERR and certify no absence fact.
     It never opens an abstraction while hashing or importing. *)
  (* Metadata-only preflight precedes the first new import theorem.
     Batches may plan every source before executing any source bridge. *)
  type import_plan
  val plan_imports : graph -> scope -> int -> Term.term list ->
    import_plan list
  val plan_import : graph -> scope -> int -> Term.term -> import_plan
  val execute_import : import_plan -> source
  val import : graph -> scope -> int -> Term.term -> source
  val import_uncapped : graph -> scope -> Term.term -> source
  (* Retain an actual uninterpreted operand without opening its syntax.
     New leaves intern only the public result Type, with UNKNOWN size/FV.
     Existing imports may retain their precise metadata. The exact native
     REFLEXIVITY bridge supplies no rewrite authority. *)
  val retain_source : graph -> scope -> Term.term -> source
  (* Raw-size admission precedes dest_abs and bounded alpha comparison.
     Nested binders are admitted under the same enclosing raw-size limit. *)
  val admit_binder : graph -> scope -> int -> Term.term -> source
  (* Parser-owned binders: the graph body must already be bounded and must
     contain no opaque node before construction of the HOL abstraction. *)
  val abstraction : graph -> scope -> int -> node * node -> node

  (* Closed, checked equality; IDs and pointer identity never establish a
     semantic rewrite. Opaque independent residues cannot be aligned. *)
  val equality : graph -> node * node -> Thm.thm
  (* Preserve owned variable IDs when a completed bounded block returns to
     an ancestor frame. Closed admitted binders remain retained atoms;
     applications use checked local congruence. Unknown dependencies cannot
     authorize a frame change. *)
  val rehome : graph -> scope -> node -> source
  val reachable : graph -> node list -> node list
  (* Enclosing proof blocks treat completed admitted binders as atoms. *)
  val block_reachable : graph -> node list -> node list
  (* Saturates at limit + 1; NONE means an opaque node has unknown size. *)
  val unfolded_nodes : graph -> metric -> int -> node -> int option
  (* Identity/ownership-preserving version; NONE is an unknown opaque view. *)
  val free_variable_nodes : graph -> node -> node list option

  (* Exact graph-owned placeholder/node pairs are already reserved.
     Other schema holes retain ordinary name-collision checks. No allocation. *)
  val reserve_schema_holes : graph -> (Term.term * node) list -> unit
  val placeholder : graph -> node -> Term.term
end
