(* A supplied theorem and its application views belong to one tactic
   invocation.  Consumers retain the source when deriving further views. *)
signature clasetFacts =
sig
  type term = Term.term
  type hol_type = Type.hol_type
  type thm = Thm.thm

  type fact
  type environment
  type view =
    {source_id : int, source : thm, theorem : thm,
     support : term list}

  (* Fixed variables are genuine free variables shared with the initial
     goal, plus variables in theorem support.  Other genuine free
     variables and loose type variables are freshened separately for each
     citation.  Quantified variables remain quantified until a consumer
     applies the theorem. *)
  val create : Abbrev.goal -> thm list -> environment
  (* Charge fact classification as Candidate and first construction of
     each cached schematic view as Normalization. *)
  val create_with_charge :
    (searchBudget.kind -> unit) ->
    Abbrev.goal -> thm list -> environment
  val facts : environment -> fact list
  val source_id : fact -> int
  val source : fact -> thm
  val support : fact -> term list
  val fixed_terms : fact -> term list
  val fixed_types : fact -> hol_type list
  (* A rigid fact has no conclusion variables that matching can change. *)
  val has_schematic_variables : fact -> bool
  (* A consumer that fixes assumption types needs another theorem view
     to use this fact at a carrier exposed after the initial goal. *)
  val has_schematic_types : fact -> bool
  (* A literal view is the source theorem itself.  A schematic view
     renames the fact's loose variables and type variables to fresh ones;
     it is built once per fact and cached. *)
  val literal_view : fact -> view
  val schematic_view : fact -> view
  val schematic_views : environment -> view list
  (* Rewrites the view's theorem with the conversion, keeping its source
     ID and source; support becomes all hypotheses of the result,
     including new rewrite obligations. *)
  val transport_view : Abbrev.conv -> view -> view
  (* match_view fact pattern site matches pattern, a subterm of the
     fact's schematic view, against site and instantiates that view; the
     fixed variables and fixed type variables cannot be instantiated.
     NONE if they do not match. *)
  val match_view : fact -> term -> term -> view option
  (* The schematic view of a fact whose source conclusion, below its
     outer universal quantifiers, is an implication; NONE, without
     building the view, for any other fact. *)
  val implication_rule_view : fact -> view option
  (* One view per equational top-level conjunct of each fact's
     conclusion -- an equation, possibly under universal quantifiers and
     implications -- projected from the fact's schematic view, with its
     source ID and support.  A fact with no such conjunct builds no view.
     Aesop's normaliser rewrites with these views; the facts themselves
     stay assumptions for safe and forward rules. *)
  val equational_views : environment -> view list
end
