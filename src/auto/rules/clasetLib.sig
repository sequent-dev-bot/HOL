signature clasetLib =
sig
  include Abbrev

  type rulekind = clasetRules.rulekind
  type rulespec = clasetRules.rulespec
  type tag = clasetRules.tag
  type brl = clasetRules.brl
  type info = clasetRules.info

  type claset
  type claset_part

  (* A declaration as the retrieval paths return it.  [info] holds the
     rule forms clasetRules.ext_info derived when the rule was declared,
     so an engine reads them here instead of re-deriving them from [thm]
     on every goal expansion. *)
  type aesop_rule =
    {name : string, spec : rulespec, thm : thm, info : info}

  val empty_cs : claset

  val add_rule : rulespec -> string * thm -> claset -> claset

  (* Adds a rule a library derived from a user declaration.  Behaves as
     add_rule, but warns about nothing -- the caller never named the rule,
     and invocation-scoped tactics would warn on every goal -- and a rule
     duplicating an installed rule of the same kind is added rather than
     dropped, so each declaration owns the rules derived from it and
     retracting one leaves another's in place.  A name already in use is
     still refused, silently. *)
  val add_derived_rule : rulespec -> string * thm -> claset -> claset

  (* add_rule of each rule in turn, all under the one spec. *)
  val add_rules : rulespec -> (string * thm) list -> claset -> claset
  val add_selims : (string * thm) list -> claset -> claset
  val remove_rule : string -> claset -> claset
  val merge_cs : claset * claset -> claset

  (* The claset of the context a tactic is run in; the_claset is that of
     the ambient context. *)
  val the_claset_of : Context.t -> claset
  val the_claset : unit -> claset
  val export_rule : rulespec -> string -> unit
  val temp_add_rule : rulespec -> string * thm -> unit
  (* The global claset always carries the rules derived from TypeBase:
     constructor injectivity and the distinctness handles, named with the
     reserved "__claset_tyinfo_" prefix.  [delrule] and [temp_delrule] on
     such a name warn and change nothing, and [delrule] records no delta,
     so the result does not depend on when the claset is first forced.
     Drop one per call with [Del], or locally with [remove_rule] and
     [with_claset].  [augment_claset] takes an arbitrary function and is
     not checked: a removal of these rules through it is undone by the
     next TypeBase catch-up, and does nothing before the first demand. *)
  val delrule : string -> unit
  val temp_delrule : string -> unit
  val augment_claset : (claset -> claset) -> unit

  val with_claset : claset -> ('a -> 'b) -> ('a -> 'b)

  val add_safe_wrapper : string * NTactical.wrapper -> claset -> claset
  val add_unsafe_wrapper : string * NTactical.wrapper -> claset -> claset
  val app_safe_wrappers : claset -> NTactical.ntactic -> NTactical.ntactic
  val app_unsafe_wrappers : claset -> NTactical.ntactic -> NTactical.ntactic

  (* Declarations with a matching derived conclusion, in [rules_of] order.
     Classical replay checks the hypotheses and chooses the matching variant
     among the plain, swapped, and duplicated forms. *)
  val rules_for_derived_concl : claset -> term -> aesop_rule list
  (* Every declaration of the claset, in canonical declaration order. *)
  val rules_of : claset -> (rulespec * (string * thm)) list
  (* The claset's Norm declarations: [rules_of] filtered by kind,
     precomputed for the aesop normalisation phase, which applies all of
     them to every goal instead of retrieving by goal shape. *)
  val norm_rules : claset -> aesop_rule list
  val pp_claset : claset Parse.pprinter

  val safe0_part : claset -> claset_part
  val safep_part : claset -> claset_part
  val unsafe_part : claset -> claset_part
  val dup_part : claset -> claset_part
  (* Whether this partition can generate lazy constructor clashes. *)
  val has_distinct_rules : claset_part -> bool
  (* The term queries the static net, with every free variable
     schematic; the record is the query for lazy constructor pairs: the
     term, its genuine metas, and which type variables are schematic.
     [checkpoint] runs before each unit of retrieval work; [derive] runs
     once before each constructor pair not yet derived and cached in the
     claset.  [unify_intro_candidates_measured] treats every free
     variable and type variable as schematic. *)
  val unify_elim_candidates_with :
    {checkpoint : unit -> unit, derive : unit -> unit} ->
    claset_part -> term ->
    {q : term, qvars : term HOLset.set, flexible_type : hol_type -> bool} ->
    (tag * brl) list
  val unify_intro_candidates_measured :
    (unit -> unit) -> claset_part -> term -> (tag * brl) list
  (* A prepared rule (the theorem and its type variables) is present only
     for an indexed theorem that canonicalisation left unchanged. *)
  type prepared_rule = (thm * hol_type list) Portable.HOLSusp.susp
  type classical_entry = (tag * brl) * prepared_rule option
  (* Intro candidates for every conclusion term and elim candidates for
     every assumption term, sorted together by tag.  [query_metas],
     [flexible_type] and [derive] (on constructor-pair cache misses) are
     used only when [unify] is set. *)
  val prepared_classical_candidates :
    {unify : bool, derive : unit -> unit,
     query_metas : term -> term HOLset.set, flexible_type : hol_type -> bool} ->
    claset_part ->
    {conclusion : term list, assumptions : term list list} ->
    classical_entry list

  (* Aesop retrieval is unification-based and retains each declaration's
     complete rulespec.  Target candidates comprise Intro rules;
     hypothesis candidates comprise Elim, Dest, and Forward rules.  Safe
     rules precede unsafe rules.  Within those groups the order is
     classical candidate order, and decreasing success percentage (NONE
     counting as 50) followed by classical candidate order, respectively.
     Hypothesis candidates include the lazy constructor-clash rules. *)
  val aesop_target_rules :
    claset -> {q : term, qvars : term HOLset.set} -> aesop_rule list
  (* The checkpoint runs before each step of constructor-pair enumeration
     and derivation; the net query itself is not measured. *)
  val aesop_hyp_rules_measured :
    (unit -> unit) -> claset ->
    {q : term, qvars : term HOLset.set, flexible_type : hol_type -> bool} ->
    aesop_rule list

  val SIntro : thm -> thm
  val Intro : thm -> thm
  val SElim : thm -> thm
  val Elim : thm -> thm
  val SDest : thm -> thm
  val Dest : thm -> thm
  val Simp : thm -> thm
  val Iff : thm -> thm
  val Norm : thm -> thm
  val Forward : thm -> thm
  val SForward : thm -> thm
  val Del : string -> thm

  val destSIntro : thm -> thm option
  val destIntro : thm -> thm option
  val destSElim : thm -> thm option
  val destElim : thm -> thm option
  val destSDest : thm -> thm option
  val destDest : thm -> thm option
  val destSimp : thm -> thm option
  val destIff : thm -> thm option
  val destNorm : thm -> thm option
  val destForward : thm -> thm option
  val destSForward : thm -> thm option
  val destDel : thm -> string option

  datatype marker_payload = Theorem of thm | DeleteName of string
  type marker_info =
    {name : string, spec : rulespec option, payload : marker_payload}
  val marker_of : thm -> marker_info option

  val process_claset_tags : thm list -> claset -> claset * thm list

  (* [transport_rules {safe_only} base effective] lists base's
     declarations, then effective's marker declarations; with safe_only,
     only the safe ones.  [prepare_transported_rule rule th] derives th's
     rule forms under rule's spec and returns a function adding th, as a
     derived rule, under a given name -- or NONE if th falls in another
     safe class (Safe0/SafeP) than rule. *)
  type transport_rule
  val transport_rules :
    {safe_only : bool} -> claset -> claset -> transport_rule list
  val transport_rule_theorem : transport_rule -> thm
  val prepare_transported_rule :
    transport_rule -> thm -> (string -> claset -> claset) option

  (* The first name of the form "<prefix><n>", with n at least [from],
     that no declaration in the claset uses.  Invocation-scoped rules --
     from marker arguments and supplied facts -- are named this way, so
     that such a rule can never collide with a user declaration. *)
  val fresh_rule_name : {prefix : string, from : int} -> claset -> string
  (* In an insertion-only batch, reuse the returned suffix as [from]. *)
  val fresh_rule_name_indexed :
    {prefix : string, from : int} -> claset -> string * int

  type simp_arg_split =
    {simp_rules : thm list,
     iff_rules : thm list,
     simp_controls : thm list,
     rest : thm list}
  (* Splits the arguments into Simp- and Iff-marked theorems (unwrapped),
     other markerLib directives such as Split/ExclX (unchanged), and the
     rest, each in input order.  Builds no simpset. *)
  val classify_simp_args : thm list -> simp_arg_split

  (* Assemble the classical rules and inserted facts for one tactic
     invocation.  Engines insert the facts with INSERT_FACTS_TAC, lifting it
     into their own tactic representation where necessary. *)
  val invocation_claset : claset -> thm list -> claset * thm list

  (* [extend] is given the context the invocation's tactic is applied
     in. *)
  type 'a invocation_simpset =
    {base : 'a,
     extend :
       {iff_prefix : string, simp_rules : thm list, iff_rules : thm list,
        claset : claset, simpset : 'a, context : Context.t} ->
       claset * 'a}

  (* Safe consumers insert each literal fact.  Search consumers declare
     each implication's schematic view as an unsafe Dest rule and insert
     only the other facts and the implications the claset declines.
     Tableau consumers also declare a schematic safe Intro view of a
     non-implication fact with loose type variables, and insert the fact
     as well.  All routes share one invocation fact environment. *)
  datatype fact_consumer = SafeFacts | SearchFacts | TableauFacts

  (* The fact environment belongs to the tactic application and retains
     the original theorems alongside lazily demanded schematic views. *)
  val with_invocation_fact_env :
    {iff_prefix : string,
     extra_markers : thm list -> claset -> claset * thm list,
     consumer : fact_consumer} ->
    (claset -> 'a option -> thm list ->
     clasetFacts.environment -> tactic) ->
    claset -> 'a invocation_simpset option -> thm list -> tactic
  val with_invocation_fact_env_budgeted :
    searchBudget.budget ->
    {iff_prefix : string,
     extra_markers : thm list -> claset -> claset * thm list,
     consumer : fact_consumer} ->
    (claset -> 'a option -> thm list ->
     clasetFacts.environment -> tactic) ->
    claset -> 'a invocation_simpset option -> thm list -> tactic

  (* The extra_markers of an engine with no marker vocabulary of its own:
     every fact is passed on unchanged. *)
  val no_extra_markers : thm list -> claset -> claset * thm list

  (* with_context_claset consumer body facts runs body on the claset of
     the context the tactic is applied in, with the facts installed for
     consumer and no simpset half. *)
  val with_context_claset :
    fact_consumer -> (claset -> tactic) -> thm list -> tactic

  (* Inserts the facts so that they appear in the assumption list in the
     order given.  They occupy the most-recent end, ahead of the goal's own
     assumptions, which is what the classical engines' recency tie-break and
     FIRST_ASSUM see first; Isabelle's cut_facts_tac instead makes them the
     first premises, so a traversal that starts from the oldest assumption
     -- asm_full_simp's, for one -- reaches them last rather than first.

     A fact carrying a type variable the goal never mentions is
     inserted at the instances the goal determines for it, and as
     written where it determines none.  Genuine free variables in the
     original theorem that are shared with the goal keep their types;
     quantified variables are freshly specialized and never classified
     as fixed by a coincidentally equal goal-variable name.  Hypothesis
     support keeps its types.  A fact whose type variables all occur in
     the goal is inserted as written, followed by the instances the goal
     determines.  An assumption's type variables are fixed, where
     Isabelle's [using] leaves a fact's schematic and instantiates them
     per use, so a fact may contribute more than one assumption, one per
     distinct instance. *)
  val INSERT_FACTS_TAC : thm list -> tactic
  (* The compatibility insertion path charged to an invocation budget.
     Subterm and match attempts charge Candidate, theorem instances
     charge Normalization, and admitted assumptions charge Application.
     A limit is raised before the next unit of work starts. *)
  val INSERT_FACTS_TAC_BUDGETED :
    searchBudget.budget -> thm list -> tactic

  (* The persistent form of a rule name, as recorded in the claset delta
     stream: a bare name (taken in the current theory) or "Thy.Name"
     becomes the "Thy$Name" key; a name containing "$", or with more than
     one ".", is returned unchanged.  No theorem lookup is made. *)
  val normalise_rule_name : string -> string

  (* A contribution must be pure and deterministic.  Its result for a given
     tyinfo may be evaluated more than once; invocation count and timing are
     not API guarantees. *)
  val register_tyinfo_contribution :
      string * (TypeBasePure.tyinfo -> (rulespec * (string * thm)) list)
      -> unit

  val iff_rules :
    string -> thm -> (rulespec * (string * thm)) list

  val claset_config : {hyp_subst_tac : tactic, size_of : goal -> int}
end
