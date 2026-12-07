signature benchAmbient =
sig
  (* The translation's definitional equations, one theorem per mined
     constant.  A translated goal mentions constants Isabelle introduced
     with [fun], [definition] and the like; the source proof never names
     their equations because an Isabelle method reads its simpset
     without naming it.  [ambient_definitions] is the subset Isabelle's
     simpset carries.  The selftest holds this set against what the
     translation theory records. *)
  val definitions : benchLib.named_thm list

  (* True of a theorem that states equations, which is what a definition
     contributes to a simpset.  A translated type's [TY_DEF] predicate
     is not one.  The selftest reads the translation theory through it
     to check nothing the theory defines is missing above. *)
  val equational : Term.term -> bool

  (* The subset of [definitions] whose equations Isabelle's own simpset
     carries.  [benchIsabelleAmbient] records how Isabelle introduces
     each translated constant, one constant at a time, with the source
     line that says so, and this is the set the corpus is measured
     under. *)
  val ambient_definitions : benchLib.named_thm list

  (* The whole ambient context as recipe arguments:
     [ambient_definitions], the correspondence [source_sorted_wrt_bridge]
     and [declared_results], then [declared_rules].  The rewrites reach
     only the methods that read a simpset, the classical rules only
     those that read a claset ([benchLib.argument_reaches]). *)
  val arguments : benchLib.method_arg list

  (* [arguments] cut to what was in scope where the goal was proved,
     which is what the measurement hands a goal.  The argument is the
     goal's own Isabelle line, "src/HOL/<theory>.thy:<line>".  Isabelle
     reads a theory in order and sees only what it imports, so a result
     declared below a proof, or in a theory that imports the proof's,
     was not in that proof's simpset or claset: [Pow_Compl] at
     Set.thy:1610 had nothing about [Sigma], which Product_Type
     introduces.  The cut covers both halves, since a classical rule
     that cannot fire still costs a search the nodes it is tried at.

     The cut reads mined provenance and never the goal's statement, so
     the context cannot be tuned against a goal.  It raises on a theory
     [benchIsabelleAmbient] has no order for. *)
  val arguments_at : string -> benchLib.method_arg list

  (* The Isabelle line each argument of [arguments] is declared at.
     Definitions answer from [benchIsabelleAmbient]; this raises on an
     argument neither table covers. *)
  val declaration_site : string -> string

  (* The results Isabelle declares simp or iff about a translated
     constant, which its simp step has and a context of definitions
     alone does not.  One that states a corpus goal -- two Isabelle
     facts can translate onto one HOL4 theorem -- is withheld on that
     goal, as a citation stating its goal is.  [arguments] carries them
     read through the ambient alias definitions, which have already
     rewritten the goal by the time one of them is tried. *)
  val declared_results : benchLib.named_thm list

  (* The results Isabelle declares [intro]/[elim]/[dest] about a
     translated constant whose definition it withholds.  No rewrite
     stands in for one: a classical rule takes a term apart in a
     direction the simplifier will not run.  Each cites the declaration
     it transplants and carries the safety Isabelle gives it, [!] being
     safe, except [map_add_SomeD] (see benchAmbient.sml). *)
  val declared_rules : benchLib.method_arg list

  (* The entries of [definitions] that define one constant: every
     clause heads on the same one.  A [define_new_type_bijections]
     theorem is not one of them -- its clauses relate two constants,
     and it is a characterisation rather than an unfolding. *)
  val wrapper_definitions : benchLib.named_thm list

  (* Loading this structure installs [wrapper_definitions] as
     benchLib's definitional context, so that a rule stating a goal
     under the translation's constants is recognised as stating it, and
     installs [source_sorted_wrt_bridge] and the alias definitions as
     benchLib's ambient correspondences, so a recipe's own rules are
     offered on both sides of them. *)
end
