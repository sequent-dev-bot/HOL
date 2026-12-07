signature clasetGoal =
sig
  include Abbrev

  type store = clasetMeta.store
  type meta = clasetMeta.meta
  type tymeta = clasetMeta.tymeta

  type cgoal = {params : term list, asl : term list, w : term}
  type replay_script = clasetReplay.script
  type exact_prefix_descriptor = clasetReplay.exact_prefix_descriptor
  type exact_prefix_rebuild = clasetReplay.exact_prefix_rebuild
  type binding_mark = {terms : meta list, types : tymeta list}
  type binding_marks = binding_mark list
  type spellings = {conclusion : term list, assumptions : term list list}
  type node

  val empty_mark : binding_mark
  (* The metavariables, and type metavariables, occurring in the terms. *)
  val marked_terms : term list -> meta list
  val marked_types : term list -> tymeta list

  (* Every term of the goal is reduced by [clasetNorm.goal_reduce_conv].
     Assumptions, including markerLib labels and abbreviations, keep their
     order and get no special treatment. *)
  val from_goal : goal -> node
  val create : {goals : cgoal list, store : store, level : int} -> node

  val goals : node -> cgoal list
  val goal_count : node -> int
  (* Number of children which replaced the selected parent goal. *)
  val child_count : node -> node -> int
  val store : node -> store
  val replay : node -> replay_script
  val replay_length : node -> int
  val record_step : clasetReplay.step_record -> node -> node
  val level : node -> int

  (* Paths identify goal ancestry for per-subtree search commitment.
     A branching replacement extends its parent's path; a one-child
     replacement preserves it. *)
  val goal_paths : node -> int list list
  val binding_marks : node -> binding_marks
  val set_store : store -> node -> node
  val set_level : int -> node -> node
  val set_binding_marks : binding_marks -> node -> node

  (* Select and register an eigenvariable fresh for the node's complete
     history, including parameters belonging to already closed siblings. *)
  val fresh_eigen : node -> term -> term * store

  val goal_at : node -> int -> cgoal
  (* The first position in the range whose goal does not stand on an
     unknown -- a metavariable the store has not bound -- or [start] if
     all do.  Nothing in such a conclusion constrains the unknown, so
     only a step that guesses it closes the goal. *)
  val first_settled_position : node -> {start : int, count : int} -> int
  val replace_goal : node ->
                     {pos : int, children : cgoal list, store : store} ->
                     node

  (* New assumptions are added at the head.  [cons_assumptions [q1,q2]]
     therefore produces q2 :: q1 :: asl, as successive DISCH steps do. *)
  val cons_assumption : term -> cgoal -> cgoal
  val cons_assumptions : term list -> cgoal -> cgoal

  (* [children] strips only each premise's outer !-then-==> prefix.
     Assumption positions are one-based. *)
  val children : node ->
      {pos : int, premises : term list, consumed : int option} ->
      cgoal list * store
  val exact_blast_children : node ->
      {pos : int, premises : term list,
       prefixes : exact_prefix_descriptor list,
       consumed : int option} ->
      cgoal list * store * exact_prefix_rebuild list

  (* Isabelle's size_of_term: atoms and abstractions count one;
     applications themselves count nothing. *)
  val term_size : term -> int
  val size : node -> int

  (* Equality and ordering ignore replay/search bookkeeping.  Parameters are
     canonically rebound, so both operations respect alpha-conversion. *)
  val canonical_rendering : node -> term
  val equal : node * node -> bool
  val compare : node * node -> order

  (* [render] exposes engine metavariables as their reserved marked frees,
     so HOL4 tactics treat them as rigid.  [unrender] lifts a tactic's
     result back: it rejects a result carrying a term or type marker absent
     from the rendered input, or a new free variable that is not fresh, and
     lifts the new frees as eigenparameters.  When the rendered goal
     carries markers it records the validation as an opaque Wrapper replay
     step; otherwise the caller records the step.  Wrappers therefore
     cannot instantiate engine metavariables. *)
  val render : node -> int -> goal
  val render_goals : node -> goal list
  val unrender : node -> int -> goal list * validation -> node option
  (* Each child as a goal of the node, over the parameters of the goal at
     the position and the child's own new free variables, which are also
     returned. *)
  val lift_children :
    node -> int -> goal list -> (cgoal * term list) list
  (* Registers each variable not yet an eigenvariable; NONE when one is
     not fresh. *)
  val register_eigens : term list -> store -> store option

  (* Each formula of the rendered goal as posed and as
     [clasetNorm.membership_conv], [crossed_conv] and [applied_conv] spell
     it, without repeats: the forms a rule-index lookup asks for. *)
  val lookup_spellings : node -> int -> spellings
end
