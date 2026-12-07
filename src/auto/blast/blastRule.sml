structure blastRule :> blastRule =
struct

open HolKernel boolSyntax blastTerm listUtil

infix 9 $
infix |->

type hol_term = Term.term
type thm = Thm.thm
type goal = Abbrev.goal
type pterm = blastTerm.term
type var = blastTerm.var

datatype origin =
    Stored of {is_elim : bool, theorem : thm}
  | ImpIntro
  | AllIntro

type tableau_rule =
  {origin : origin,
   pattern : pterm,
   premises : pterm list list,
   hidden_assumptions : int option list}

type monitor =
  {candidate : unit -> unit,
   conversion : unit -> unit,
   checkpoint : unit -> unit}

datatype copy_plan = ShareAll | CopyAll | CopyAt of int list

type templates =
  {rules : tableau_rule list,
   copy_plan : copy_plan Portable.HOLSusp.susp}

val unshared_templates = Portable.HOLSusp.delay (fn () => CopyAll)
val empty_templates =
  {rules = [], copy_plan = Portable.HOLSusp.delay (fn () => ShareAll)}

type entry =
  {formula : pterm,
   safe : bool,
   vars : var list,
   rules : templates,
   stamp : int}

datatype head_tag =
    HAbs
  | HBound of int
  | HConst of KernelSig.kernelname
  | HFvar of string
  | HGoal
  | HGoalBody of head_tag
  | HFalse
  | HSkolem of string
  | HVar

type cache_key = bool * int * head_tag

fun head_tag_rank HAbs = 0
  | head_tag_rank (HBound _) = 1
  | head_tag_rank (HConst _) = 2
  | head_tag_rank (HFvar _) = 3
  | head_tag_rank HGoal = 4
  | head_tag_rank (HGoalBody _) = 5
  | head_tag_rank HFalse = 6
  | head_tag_rank (HSkolem _) = 7
  | head_tag_rank HVar = 8

fun head_tag_compare (left, right) =
  case Int.compare (head_tag_rank left, head_tag_rank right) of
      EQUAL =>
        (case (left, right) of
             (HBound i, HBound j) => Int.compare (i, j)
           | (HConst a, HConst b) => KernelSig.name_compare (a, b)
           | (HFvar a, HFvar b) => String.compare (a, b)
           | (HGoalBody a, HGoalBody b) => head_tag_compare (a, b)
           | (HSkolem a, HSkolem b) => String.compare (a, b)
           | _ => EQUAL)
    | order => order

fun bool_compare (false, true) = LESS
  | bool_compare (true, false) = GREATER
  | bool_compare _ = EQUAL

fun cache_key_compare
      ((safe_left, vars_left, head_left),
       (safe_right, vars_right, head_right)) =
  case bool_compare (safe_left, safe_right) of
      EQUAL =>
        (case Int.compare (vars_left, vars_right) of
             EQUAL => head_tag_compare (head_left, head_right)
           | order => order)
    | order => order

fun stable_head_tag formula =
  case head_of formula of
      Const (name, _) => HConst name
    | Skolem (name, _) => HSkolem name
    | Fvar name => HFvar name
    | Goal => HGoal
    | False => HFalse
    | Var _ => HVar
    | Bound index => HBound index
    | Abs _ => HAbs
    | _ $ _ => raise Fail "blastRule.stable_head_tag"

(* A syntactic variable head is the only head whose [aconv] class can
   change after insertion.  Its stable key remains [HVar], while this
   helper identifies the additional concrete bucket that a lookup may
   have to inspect after the variable is assigned. *)
fun resolved_head_tag formula =
  case head_of formula of
      Var variable =>
        (case !variable of
             NONE => HVar
           | SOME assigned => resolved_head_tag assigned)
    | head => stable_head_tag head

fun dereference (term as Var variable) =
      (case !variable of
           NONE => term
         | SOME assigned => dereference assigned)
  | dereference term = term

fun formula_tag view head_tag formula =
  case view formula of
      left $ body =>
        (case view left of
             Goal => HGoalBody (head_tag body)
           | _ => head_tag formula)
    | _ => head_tag formula

fun containsZeroMeasured checkpoint =
  existsMeasured checkpoint (fn i => i = 0)

datatype cache = Cache of
  {contents :
     {entries : (cache_key, entry list) Redblackmap.dict,
      newest : entry option} ref,
   conversions : int ref,
   hits : int ref,
   level : traceUtil.level}

fun newCache level =
  Cache
    {contents = ref
       {entries = Redblackmap.mkDict cache_key_compare, newest = NONE},
     conversions = ref 0, hits = ref 0,
     level = level}

fun cache_level (Cache {level, ...}) = level

fun conversionCount (Cache {conversions, ...}) = !conversions
fun hitCount (Cache {hits, ...}) = !hits

(* Skolem identity is name identity in blastTerm.  A session-global supply
   therefore prevents separate node caches from accidentally sharing one. *)
val skolem_names = ref 0

fun freshName _ prefix =
  (skolem_names := !skolem_names + 1;
   prefix ^ Int.toString (!skolem_names))

val tracer =
    traceUtil.create {group = "blast", max = 7, emit = Feedback.HOL_MESG}

val generic_cache :
  (KernelSig.kernelname, hol_type * hol_type list) Redblackmap.dict ref =
  ref (Redblackmap.mkDict KernelSig.name_compare)

fun generic_info (name as {Thy, Name}) =
  case Redblackmap.peek (!generic_cache, name) of
      SOME info => info
    | NONE =>
        let
          val generic = type_of (prim_mk_const {Thy = Thy, Name = Name})
          val info = (generic, Type.type_vars generic)
        in
          generic_cache :=
            Redblackmap.insert (!generic_cache, name, info);
          info
        end

fun member_term_measured checkpoint tm =
  existsMeasured checkpoint (Term.aconv tm)

fun translatorMeasured checkpoint
      {rigid_types, goal_frees, rule_vars} =
  let
    val term_map : (hol_term, pterm) Redblackmap.dict ref =
      ref (Redblackmap.mkDict Term.compare)
    val type_map : (hol_type, pterm) Redblackmap.dict ref =
      ref (Redblackmap.mkDict Type.compare)

    fun encode_type ty =
      let
        val _ = checkpoint ()
      in
        if Type.is_vartype ty then
          if rigid_types then Fvar (Type.dest_vartype ty)
          else
            (case Redblackmap.peek (!type_map, ty) of
                 SOME value => value
               | NONE =>
                   let val value = Var (ref NONE)
                   in
                     type_map :=
                       Redblackmap.insert (!type_map, ty, value);
                     value
                   end)
        else
          let
            val {Thy, Tyop, Args} = Type.dest_thy_type ty
            val head = Const ({Thy = Thy, Name = Tyop}, [])
          in
            list_comb (head, mapMeasured checkpoint encode_type Args)
          end
      end

    fun generic {Thy, Name} =
      let
        val name = {Thy = Thy, Name = Name}
        val _ = checkpoint ()
      in
        case Redblackmap.peek (!generic_cache, name) of
            SOME info => info
          | NONE =>
              let
                val _ = checkpoint ()
                val generic =
                  type_of (prim_mk_const {Thy = Thy, Name = Name})
                val _ = checkpoint ()
                val info = (generic, Type.type_vars generic)
              in
                generic_cache :=
                  Redblackmap.insert (!generic_cache, name, info);
                info
              end
      end

    fun const_args {Thy, Name, Ty} =
      let
        val _ = checkpoint ()
        val (generic_type, generic_vars) = generic {Thy = Thy, Name = Name}
        val _ = checkpoint ()
        val subst = Type.match_type generic_type Ty
      in
        mapMeasured checkpoint
          (encode_type o Type.type_subst subst) generic_vars
      end

    fun fresh_variable tm make =
      (checkpoint ();
       case Redblackmap.peek (!term_map, tm) of
           SOME value => value
         | NONE =>
             let val value = make ()
             in
               term_map := Redblackmap.insert (!term_map, tm, value);
               value
             end)

    fun variable depth bounds tm =
      (checkpoint ();
       case Redblackmap.peek (bounds, tm) of
           SOME binder_depth => Bound (depth - binder_depth)
         | NONE =>
             if member_term_measured checkpoint tm rule_vars then
               fresh_variable tm (fn () => Var (ref NONE))
             else if goal_frees then
               fresh_variable tm
                 (fn () => Skolem (freshName () "*Free*", []))
             else
               let val (name, _) = dest_var tm in Fvar name end)

    fun from depth bounds tm =
      let
        val _ = checkpoint ()
      in
        if is_const tm then
          let
            val info as {Thy, Name, ...} = dest_thy_const tm
            val args = const_args info
          in
            Const ({Thy = Thy, Name = Name}, args)
          end
        else if is_var tm then variable depth bounds tm
        else if is_abs tm then
          let
            val (binder, body) = dest_abs tm
            val (name, _) = dest_var binder
            val body_depth = depth + 1
            val body_bounds =
              Redblackmap.insert (bounds, binder, body_depth)
            val body' = from body_depth body_bounds body
          in
            case body' of
                f $ Bound 0 =>
                  (checkpoint ();
                   if containsZeroMeasured checkpoint
                        (loose_bnos_measured checkpoint f) then
                     Abs (name, body')
                   else incr_boundvars_measured checkpoint ~1 f)
              | _ => Abs (name, body')
          end
        else
          let
            val (rator, argument) = dest_comb tm
            val rator' = from depth bounds rator
            val argument' = from depth bounds argument
          in
            rator' $ argument'
          end
      end
  in
    fn hol_term =>
      from 0 (Redblackmap.mkDict Term.compare) hol_term
  end

(* [IN] is a boolTheory constant, [IN = \x f. f x], so [x IN P] and [P x] are
   one proposition.  A tableau cannot re-derive the crossing the way the
   classical engine does -- it compares pterms it has already built -- so the
   membership spelling is the form blast holds: everything that becomes a
   pterm crosses on the way in, goal and rule alike, and the two then meet.
   Membership is the stable spelling under instantiation: a set inside
   [x IN A] stays inside it however [A] is instantiated, where [A x] with [A]
   a set former is an atom no rule can see.  Reconstruction replays on the
   classical engine, which crosses wherever it compares two forms. *)
(* The goal is reduced on the way in, as it is when it enters the
   classical engine: blast holds pterms it has already crossed, so a
   redex the goal carried would otherwise stay in the branch with no
   step able to see past it.  [goal_reduce_conv] is the engines' shared
   normal form for a goal, which is what lets a branch blast closes be
   replayed by the classical engine. *)
fun crossed_with is_hole tm =
  boolSyntax.rhs
    (Thm.concl
      (Conv.THENC (clasetNorm.goal_reduce_conv,
                   clasetNorm.membership_conv_with is_hole)
        tm))

(* A goal carries no holes; a rule's schematic variables are its own. *)
fun crossed tm = crossed_with (fn _ => false) tm

fun fromGoalTerm tm =
  translatorMeasured (fn () => ())
    {rigid_types = true, goal_frees = true, rule_vars = []} tm

fun initialBranchMeasured checkpoint (assumptions, conclusion) =
  let
    val from =
      translatorMeasured checkpoint
        {rigid_types = true, goal_frees = true, rule_vars = []}
    val _ = checkpoint ()
    val conclusion' = from (crossed conclusion)
  in
    mkGoal conclusion' ::
      mapMeasured checkpoint (fn formula => from (crossed formula))
        assumptions
  end

fun initialBranch goal = initialBranchMeasured (fn () => ()) goal

fun proto_imp ((Const ({Thy = "min", Name = "==>"}, _) $ left) $ right) =
      SOME (left, right)
  | proto_imp _ = NONE

fun dest_forall_body (Const ({Thy = "bool", Name = "!"}, _) $ predicate) =
      SOME predicate
  | dest_forall_body _ = NONE

fun apply_predicate_measured checkpoint predicate argument =
  (checkpoint ();
   case predicate of
       Abs (_, body) => subst_bound_measured checkpoint (argument, body)
     | _ => predicate $ argument)

fun skoPremMeasured checkpoint cache vars term =
  (checkpoint ();
   case dest_forall_body term of
       SOME predicate =>
         let
           val skolem = Skolem (freshName cache "S", vars)
           val _ = checkpoint ()
           val body = apply_predicate_measured checkpoint predicate skolem
         in
           skoPremMeasured checkpoint cache vars body
         end
     | NONE => term)

fun convertPremMeasured checkpoint term =
  let
    fun strip formula =
      (checkpoint ();
       case proto_imp formula of
           SOME (premise, rest) =>
             let val (hypotheses, conclusion) = strip rest
             in (premise :: hypotheses, conclusion) end
         | NONE => ([], formula))
    val (hypotheses, conclusion) = strip term
  in
    mkGoal conclusion :: hypotheses
  end

exception ElimBadConcl
exception ElimBadPrem

fun is_false_var term =
  case term of
      Var v =>
        (case !v of
             SOME False => true
           | _ => false)
    | _ => false

fun compute_canonical_data checkpoint is_elim theorem =
  let
    val kind = if is_elim then clasetRules.Elim else clasetRules.Intro
    val form =
      clasetRules.canonical_form_of_measured checkpoint kind theorem
    fun outer_vars tm =
      (checkpoint ();
       case total dest_forall tm of
           NONE => []
         | SOME (variable, body) => variable :: outer_vars body)
    val outer = outer_vars (concl (#thm form))
    (* A rule variable in head position is a hole, not a set: [?P x] is how
       the tableau asks for a predicate, and a membership there would leave a
       first-order problem no instantiation can solve. *)
    fun hole variable = boolSyntax.tmem variable outer
    val cross = crossed_with hole
    val from =
      translatorMeasured checkpoint
        {rigid_types = false, goal_frees = false, rule_vars = outer}
    val premises =
      mapMeasured checkpoint (from o cross) (#prems form)
    val _ = checkpoint ()
    val conclusion = from (cross (#concl form))
  in
    {outer = outer, hol_conclusion = #concl form,
     premises = premises, conclusion = conclusion}
  end

(* The HOL side of a rule's conversion -- the canonical form, the
   membership crossing and the translation into prototerms -- is a
   function of the rule's statement, and a search meets the same rule
   again at every branch whose atom it indexes.  Isabelle rebuilds a rule
   from [Thm.prop_of] with no kernel inference (blast.ML:503); this port
   derives a canonical form and runs two conversions, which is affordable
   once for a rule and not once for an acquisition.  The memo is keyed on
   the statement because that is all the conversion reads, and every
   retrieval copies: the prototerms carry the mutable cells unification
   assigns, and the stored one must stay pristine. *)
type canonical_data =
  {outer : hol_term list,
   hol_conclusion : hol_term,
   premises : pterm list,
   conclusion : pterm}

val canonical_memo :
  (bool * hol_term, canonical_data) Redblackmap.dict ref =
  ref (Redblackmap.mkDict
         (Portable.pair_compare (bool_compare, Term.compare)))

fun copy_canonical checkpoint
      ({outer, hol_conclusion, premises, conclusion} : canonical_data) =
  let
    val copies = ref ([] : (var * var) list)

    fun copy_variable variable =
      (checkpoint ();
       case findMeasured checkpoint
              (fn (source, _) => source = variable) (!copies) of
           SOME (_, copy) => copy
         | NONE =>
             let
               val copy = ref NONE
               val _ = copies := (variable, copy) :: !copies
               val _ =
                 case !variable of
                     NONE => ()
                   | SOME term => copy := SOME (copy_term term)
             in
               copy
             end)

    and copy_term term =
      (checkpoint ();
       case term of
           Const (name, args) =>
             Const (name, mapMeasured checkpoint copy_term args)
         | Skolem (name, arguments) =>
             Skolem (name, mapMeasured checkpoint copy_variable arguments)
         | Fvar name => Fvar name
         | Goal => Goal
         | False => False
         | Var variable => Var (copy_variable variable)
         | Bound index => Bound index
         | Abs (name, body) => Abs (name, copy_term body)
         | left $ right => copy_term left $ copy_term right)
  in
    {outer = outer, hol_conclusion = hol_conclusion,
     premises = mapMeasured checkpoint copy_term premises,
     conclusion = copy_term conclusion}
  end

(* Only hypothesis-free theorems are memoised.  A rule carrying
   hypotheses, such as one derived from a supplied fact with support, is
   converted afresh. *)
fun canonical_dataMeasured checkpoint is_elim theorem =
  if not (List.null (Thm.hyp theorem)) then
    compute_canonical_data checkpoint is_elim theorem
  else
    let
      val key = (is_elim, Thm.concl theorem)
      val _ = checkpoint ()
    in
      case Redblackmap.peek (!canonical_memo, key) of
          SOME data => copy_canonical checkpoint data
        | NONE =>
            let
              val data = compute_canonical_data checkpoint is_elim theorem
              val stored = copy_canonical checkpoint data
            in
              canonical_memo :=
                Redblackmap.insert (!canonical_memo, key, stored);
              data
            end
    end

fun countConversion (Cache {conversions, ...}) =
  conversions := !conversions + 1

fun convertIntroMeasured checkpoint cache vars theorem =
  let
    val _ = countConversion cache
    val {premises, conclusion, ...} =
      canonical_dataMeasured checkpoint false theorem
    fun convert premise =
      convertPremMeasured checkpoint
        (skoPremMeasured checkpoint cache vars premise)
  in
    {origin = Stored {is_elim = false, theorem = theorem},
     pattern = mkGoal conclusion,
     premises = mapMeasured checkpoint convert premises,
     hidden_assumptions = mapMeasured checkpoint (fn _ => NONE) premises}
  end

fun convertIntro cache vars theorem =
  convertIntroMeasured (fn () => ()) cache vars theorem

fun weak_warning cache theorem =
  if traceUtil.enabled (cache_level cache) 1 then
    HOL_WARNING "blastRule" "convertElim"
      ("Ignoring weak elimination rule\n" ^ Parse.thm_to_string theorem)
  else ()

fun bad_conclusion_message theorem =
  "Ignoring ill-formed elimination rule:\n" ^
  "conclusion should be a variable\n" ^ Parse.thm_to_string theorem

fun delete_concl_measured_from checkpoint _ [] =
      (checkpoint (); raise ElimBadPrem)
  | delete_concl_measured_from checkpoint assumption_index
      (formula :: formulas) =
      (checkpoint ();
       case formula of
           Goal $ value =>
             if is_false_var value then (formulas, NONE)
             else
               let
                 val (remaining, hidden) =
                   delete_concl_measured_from checkpoint
                     assumption_index formulas
               in
                 (formula :: remaining, hidden)
               end
         | Const ({Thy = "bool", Name = "~"}, _) $ value =>
             if is_false_var value then
               (formulas, SOME assumption_index)
             else
               let
                 val (remaining, hidden) =
                   delete_concl_measured_from checkpoint
                     (assumption_index + 1) formulas
               in
                 (formula :: remaining, hidden)
               end
         | _ =>
             let
               val (remaining, hidden) =
                 delete_concl_measured_from checkpoint
                   (assumption_index + 1) formulas
             in
               (formula :: remaining, hidden)
             end)

fun delete_concl_measured checkpoint formulas =
  delete_concl_measured_from checkpoint 0 formulas

fun convertElimMeasured checkpoint cache vars theorem =
  let
    val _ = countConversion cache
    val data = canonical_dataMeasured checkpoint true theorem
    val outer = #outer data
    val hol_conclusion = #hol_conclusion data
    val premises = #premises data
    val conclusion = #conclusion data
    val _ = checkpoint ()
    val formula_variable =
      is_var hol_conclusion andalso
      type_of hol_conclusion = bool andalso
      member_term_measured checkpoint hol_conclusion outer
    val _ = if formula_variable then () else raise ElimBadConcl
    val false_var =
      case conclusion of
          Var variable => variable
        | _ => raise ElimBadConcl
    val (major, minors) =
      case premises of
          premise :: rest => (premise, rest)
        | [] => raise ElimBadConcl
    val _ = false_var := SOME False
    fun convert premise =
      delete_concl_measured checkpoint
        (convertPremMeasured checkpoint
           (skoPremMeasured checkpoint cache vars premise))
  in
    let val converted = mapMeasured checkpoint convert minors
    in SOME
      {origin = Stored {is_elim = true, theorem = theorem},
       pattern = major,
       premises = mapMeasured checkpoint #1 converted,
       hidden_assumptions = mapMeasured checkpoint #2 converted}
    end
  end
  handle ElimBadPrem => (weak_warning cache theorem; NONE)
       | ElimBadConcl =>
           (traceUtil.trace (cache_level cache) 1
              (fn () => bad_conclusion_message theorem);
            NONE)

fun convertElim cache vars theorem =
  convertElimMeasured (fn () => ()) cache vars theorem

fun bucket entries key =
  case Redblackmap.peek (entries, key) of
      NONE => []
    | SOME values => values

fun lookup_keys safe vars formula =
  let
    val count = length vars
    val stable = formula_tag Lib.I stable_head_tag formula
    fun resolved () = formula_tag dereference resolved_head_tag formula
    fun key tag = (safe, count, tag)
    (* A variable at the root or under the goal marker can become equal
       to a more specific entry without changing its insertion key. *)
    val compatible =
      case stable of
          HVar =>
            (case resolved () of
                 HVar => []
               | HGoalBody HVar => [key (HGoalBody HVar)]
               | goal as HGoalBody _ => [key goal, key (HGoalBody HVar)]
               | tag => [key tag])
        | HGoalBody HVar =>
            (case resolved () of
                 HGoalBody HVar => [key HVar]
               | goal => [key goal, key HVar])
        | HGoalBody _ => [key (HGoalBody HVar), key HVar]
        | _ => [key HVar]
  in
    (key stable, compatible)
  end

fun newest (NONE, right) = right
  | newest (left, NONE) = left
  | newest (left as SOME first, right as SOME second) =
      if #stamp first > #stamp second then left else right

fun find_cached find entries keys =
  List.foldl
    (fn (key, found) => newest (found, find (bucket entries key)))
    NONE keys

(* Each bucket is newest first.  Visit the buckets in stamp order so
   an ordinary lookup can stop as soon as it finds a matching entry. *)
fun find_newest_cached matches entries keys =
  let
    fun find [] right [] = List.find matches right
      | find left [] [] = List.find matches left
      | find [] right third = find right third []
      | find left [] third = find left third []
      | find (left as (x : entry) :: xs) (right as (y : entry) :: ys) [] =
          if #stamp x > #stamp y then
            if matches x then SOME x else find xs right []
          else if matches y then SOME y else find left ys []
      | find (left as x :: xs) (right as y :: ys) (third as z :: zs) =
          if #stamp x > #stamp y andalso #stamp x > #stamp z then
            if matches x then SOME x else find xs right third
          else if #stamp y > #stamp z then
            if matches y then SOME y else find left ys third
          else if matches z then SOME z else find left right zs
  in
    case map (bucket entries) keys of
        [first] => List.find matches first
      | [first, second] => find first second []
      | [first, second, third] => find first second third
      | _ => raise Fail "blastRule.find_newest_cached"
  end

datatype lookup_result = Cached of templates | Uncached of cache_key

fun cachedWith measured checkpoint (Cache {contents, hits, ...})
      safe vars formula =
  let
    fun same_measured ([], []) = true
      | same_measured (left :: lefts, right :: rights) =
          (checkpoint ();
           left = right andalso same_measured (lefts, rights))
      | same_measured _ = false
    val same =
      if measured then same_measured
      else fn pair =>
        Portable.pointer_eq pair orelse ListPair.allEq (op =) pair
    val equal = if measured then aconvMeasured checkpoint else aconv
    fun matches entry =
      #safe entry = safe andalso
      same (#vars entry, vars) andalso
      equal (#formula entry, formula)
    val {entries, newest} = !contents
    fun hit entry =
      (hits := !hits + 1; Cached (#rules (entry : entry)))

    (* Red-black lookup itself is indivisible. Measured lookup polls
       once for every visited member of a compatible head bucket. *)
    fun lookup () =
      let
        val (primary, fallback) = lookup_keys safe vars formula
        val keys = primary :: fallback
        val found =
          if measured then
            find_cached (findMeasured checkpoint matches) entries keys
          else find_newest_cached matches entries keys
      in
        case found of
            NONE => Uncached primary
          | SOME entry => hit entry
      end
  in
    (* An identical newest formula wins regardless of its insertion key. *)
    case (measured, newest) of
        (false, SOME entry) =>
          if Portable.pointer_eq (#formula entry, formula) andalso
             #safe entry = safe andalso same (#vars entry, vars)
          then hit entry else lookup ()
      | _ => lookup ()
  end

fun remember (Cache {contents, ...}) key safe vars formula rules =
  let
    val {entries, newest} = !contents
    val stamp = case newest of NONE => 0 | SOME entry => #stamp entry + 1
    val entry =
      {formula = formula, safe = safe, vars = vars, rules = rules,
       stamp = stamp}
    val values = bucket entries key
  in
    contents :=
      {entries = Redblackmap.insert (entries, key, entry :: values),
       newest = SOME entry}
  end

fun query_skeleton_measured checkpoint measured normalize need_distinct_query
      formula =
  let
    val goal = isGoal formula
    val body = if goal then rand formula else formula
    val depth = if goal then 2 else 3
    val decoded = ref []
    val variables = ref []
    val qvars = ref Term.empty_tmset

    fun strip term =
      let
        fun collect (left $ right, args) =
              (checkpoint (); collect (left, right :: args))
          | collect result = (checkpoint (); result)
      in
        collect (term, [])
      end

    fun poll_head (left $ _) = (checkpoint (); poll_head left)
      | poll_head term = (checkpoint (); term)

    val query_head = if measured then poll_head else blastTerm.head_of

    fun find_decoded variable entries =
      Option.map #2
        (findMeasured checkpoint (fn (key, _) => key = variable) entries)

    fun decode term =
      (checkpoint ();
       case term of
           Fvar name => Type.mk_vartype name
         | Var variable =>
             (case !variable of
                  SOME value => decode value
                | NONE =>
                    (case find_decoded variable (!decoded) of
                         SOME ty => ty
                       | NONE =>
                           let val ty = Type.gen_tyvar ()
                           in
                             decoded := (variable, ty) :: !decoded;
                             ty
                           end))
         | _ =>
             let
               val (head, args) = strip term
             in
               case head of
                   Const ({Thy, Name}, []) =>
                     Type.mk_thy_type
                       {Thy = Thy, Tyop = Name,
                        Args = mapMeasured checkpoint decode args}
                 | _ => Type.gen_tyvar ()
             end)

    fun constant (name, proto_args) =
      (checkpoint ();
       let
         val (generic, generic_vars) = generic_info name
               fun substitutions ([], []) = []
                 | substitutions (variable :: variables, arg :: args) =
                     (checkpoint ();
                      (variable |-> decode arg) ::
                        substitutions (variables, args))
                 | substitutions _ = []
               val subst = substitutions (generic_vars, proto_args)
               val _ = checkpoint ()
         in
           mk_thy_const
             {Thy = #Thy name, Name = #Name name,
              Ty = Type.type_subst subst generic}
         end)

    fun unknown track expected term head =
      case head of
          Var _ =>
            if not track then genvar expected
            else
              (case findMeasured checkpoint
                 (fn (key, tm) =>
                   aconvMeasured checkpoint (key, term) andalso
                   type_of tm = expected) (!variables) of
                   SOME (_, tm) => tm
                 | NONE =>
                     let val tm = genvar expected
                     in
                       variables := (term, tm) :: !variables;
                       qvars := HOLset.add (!qvars, tm);
                       tm
                     end)
        | _ => genvar expected

    fun build track expected 0 term =
          (checkpoint ();
           if track orelse measured then
             unknown track expected term (query_head term)
           else genvar expected)
      | build track expected level term =
          (checkpoint ();
           (case strip term of
                (Const (name, proto_args), actual_args) =>
                  let
                    fun apply (head, []) = head
                      | apply (head, arg :: args) =
                          let
                            val _ = checkpoint ()
                            val (domain, _) = Type.dom_rng (type_of head)
                            val arg' = build track domain (level - 1) arg
                            val _ = checkpoint ()
                          in
                            apply (mk_comb (head, arg'), args)
                          end
                    val result =
                      apply (constant (name, proto_args), actual_args)
                    val _ = checkpoint ()
                  in
                    if type_of result = expected then result
                    else genvar expected
                  end
              | (head, _) =>
                  (* A measured query polls while walking to the head. *)
                  unknown track expected term
                    (if measured then poll_head term else head))
           handle HOL_ERR _ => genvar expected)
  in
    let
      val static = build false bool depth body
      val query =
        if goal orelse not need_distinct_query then static
        else build true bool depth (normalize body)
    in
      (* Rigid goal types decode to named type variables; only the
         generated ones stand for type metas. *)
      (static,
       {q = query, qvars = !qvars, flexible_type = Type.is_gen_tyvar})
    end
  end

fun pseudoRulesMeasured checkpoint cache vars formula =
  if not (isGoal formula) then []
  else
    let
      val _ = checkpoint ()
      val body = rand formula
    in
      case proto_imp body of
          SOME (premise, conclusion) =>
            [{origin = ImpIntro, pattern = formula,
              premises = [[mkGoal conclusion, premise]],
              hidden_assumptions = [NONE]}]
        | NONE =>
            (checkpoint ();
             case dest_forall_body body of
                 SOME predicate =>
                   let
                     val skolem = Skolem (freshName cache "S", vars)
                     val _ = checkpoint ()
                     val applied =
                       apply_predicate_measured checkpoint predicate skolem
                   in
                     [{origin = AllIntro, pattern = formula,
                       premises = [[mkGoal applied]],
                       hidden_assumptions = [NONE]}]
                   end
               | NONE => [])
    end

fun isVarForm (Var _) = true
  | isVarForm (Const (name, _) $ Var _) =
      name = {Thy = "bool", Name = "~"}
  | isVarForm _ = false

(* The declaration indices of the two safe partitions are disjoint. *)
fun merge_candidates [] right = right
  | merge_candidates left [] = left
  | merge_candidates (left as (first as (tag1, _)) :: rest1)
                     (right as (second as (tag2, _)) :: rest2) =
      if clasetRules.compare_tag (tag1, tag2) = GREATER then
        second :: merge_candidates left rest2
      else first :: merge_candidates rest1 right

fun candidatesMeasured ({checkpoint, ...} : monitor) measured
      claset safe formula =
  if not (isGoal formula) andalso isVarForm formula then []
  else
    let
      val first =
        if safe then clasetLib.safe0_part claset
        else clasetLib.unsafe_part claset
      val normalize =
        if measured then blastTerm.normMeasured checkpoint
        else blastTerm.norm
      (* Only the safe zero-premise partition can hold constructor clashes;
         a measured lookup builds the distinct query regardless. *)
      val (query, distinct_query) =
        query_skeleton_measured checkpoint measured normalize
          (measured orelse clasetLib.has_distinct_rules first) formula
      val select =
        if isGoal formula then
          fn part =>
            clasetLib.unify_intro_candidates_measured checkpoint part query
        else
          fn part =>
            clasetLib.unify_elim_candidates_with
              {checkpoint = checkpoint, derive = listUtil.no_checkpoint}
              part query distinct_query
      val initial = select first
      val order = clasetRules.candidate_order_measured checkpoint
    in
      (* Each partition is already ordered, so merging suffices.  A
         measured lookup sorts instead, polling at each comparison. *)
      if safe then
        let val later = select (clasetLib.safep_part claset)
        in
          if measured then order (appendMeasured checkpoint initial later)
          else merge_candidates initial later
        end
      else if measured then order initial
      else initial
    end

(* Rule variables are assigned destructively and off-trail by unify.  A
   search cache keeps pristine templates, and every acquisition gets fresh
   rule variables and fresh rule-local Skolems.  Variables and Skolems from
   the branch formula remain shared with the branch. *)
datatype 'a skolem_names =
    NameList of (string * 'a) list
  | NameTable of (string, 'a) Redblackmap.dict

fun copyRulesWith _ false _ _ _ _ _ [] = []
  | copyRulesWith checkpoint measured
      cache vars formula fresh_skolems plan rules =
  let
    val variable_copies = ref ([] : (var * var) list)
    val skolem_copies = ref (NameList [])

    fun variable_member value =
      existsMeasured checkpoint (fn other => value = other)

    fun find_variable variable entries =
      Option.map #2
        (findMeasured checkpoint
           (fn (source, _) => source = variable) entries)

    fun lookup name names =
      case names of
          NameList entries =>
            Option.map #2
              (findMeasured checkpoint
                 (fn (source, _) => source = name) entries)
        | NameTable entries => Redblackmap.peek (entries, name)

    (* Small collections stay association lists.  A measured copy always
       uses the list, polling at each visited entry. *)
    fun insert (entry as (name, value)) names =
      case names of
          NameTable entries =>
            NameTable (Redblackmap.insert (entries, name, value))
        | NameList entries =>
            if measured orelse length entries < 8 then
              NameList (entry :: entries)
            else
              NameTable
                (Redblackmap.insertList
                   (Redblackmap.mkDict String.compare, entry :: entries))

    fun external_member name names = Option.isSome (lookup name names)

    fun insert_external name names =
      if external_member name names then names else insert (name, ()) names

    fun add_skolems term names =
      let
        val _ = checkpoint ()
      in
        case term of
            Const (_, args) =>
              fold_terms args names
          | Skolem (name, arguments) =>
              fold_vars arguments (insert_external name names)
          | Var variable =>
              (case !variable of
                   NONE => names
                 | SOME item => add_skolems item names)
          | Abs (_, body) => add_skolems body names
          | left $ right => add_skolems left (add_skolems right names)
          | _ => names
      end

    and fold_terms items names =
      List.foldl
        (fn (item, result) =>
           (checkpoint (); add_skolems item result)) names items

    and fold_vars variables names =
      List.foldl
        (fn (variable, result) =>
           (checkpoint ();
            case !variable of
                NONE => result
              | SOME item => add_skolems item result)) names variables

    fun collect_external_skolems () =
      List.foldl
        (fn (variable, names) =>
           (checkpoint ();
            case !variable of
                NONE => names
              | SOME term => add_skolems term names))
        (add_skolems formula (NameList [])) vars

    (* Only freshening a Skolem needs this information.  A measured
       acquisition collects it up front. *)
    val external_skolems =
      Portable.HOLSusp.delay collect_external_skolems
    val _ =
      if measured then
        ignore (Portable.HOLSusp.force external_skolems)
      else ()

    fun copy_variable variable =
      (checkpoint ();
       if variable_member variable vars then variable
       else
         case find_variable variable (!variable_copies) of
             SOME copy => copy
           | NONE =>
               let
                 val copy = ref NONE
                 val _ =
                   variable_copies :=
                     (variable, copy) :: !variable_copies
                 val _ =
                   case !variable of
                       NONE => ()
                     | SOME term => copy := SOME (copy_term term)
               in
                 copy
               end)

    and copy_skolem name =
      (checkpoint ();
       if not fresh_skolems orelse
          external_member name (Portable.HOLSusp.force external_skolems)
       then name
       else
         case lookup name (!skolem_copies) of
             SOME copy => copy
           | NONE =>
               let
                 val copy = freshName cache "S"
               in
                 skolem_copies := insert (name, copy) (!skolem_copies);
                 copy
               end)

    and copy_term term =
      (checkpoint ();
       case term of
           Const (name, args) => Const (name, copy_terms args)
         | Skolem (name, arguments) =>
             Skolem (copy_skolem name, copy_variables arguments)
         | Fvar name => Fvar name
         | Goal => Goal
         | False => False
         | Var variable => Var (copy_variable variable)
         | Bound index => Bound index
         | Abs (name, body) => Abs (name, copy_term body)
         | left $ right => copy_term left $ copy_term right)

    and copy_terms terms = mapMeasured checkpoint copy_term terms

    and copy_variables variables =
      mapMeasured checkpoint copy_variable variables

    fun copy_premise terms = mapMeasured checkpoint copy_term terms

    fun copy_premises premises =
      mapMeasured checkpoint copy_premise premises

    (* Each stored conversion has its own local cells, including when it
       copies cached canonical data. Its only borrowed cells are in vars,
       which are kept directly. The sole pseudo-rule may also borrow from
       the formula, which cannot contain these newly converted locals.
       Template storage and freshening preserve that separation.  A
       measured copy keeps one lookup history across all rules. *)
    fun copy_rule
          ({origin, pattern, premises, hidden_assumptions} : tableau_rule) =
      (checkpoint ();
       if measured then () else variable_copies := [];
       {origin = origin,
        pattern = copy_term pattern,
        premises = copy_premises premises,
        hidden_assumptions = hidden_assumptions})

    fun copy_at _ [] rest = rest
      | copy_at _ _ [] = raise Fail "blastRule.copy_at"
      | copy_at index (positions as position :: later) (rule :: rest) =
          if index = position then
            copy_rule rule :: copy_at (index + 1) later rest
          else rule :: copy_at (index + 1) positions rest
  in
    case plan of
        ShareAll => rules
      | CopyAll => mapMeasured checkpoint copy_rule rules
      | CopyAt positions => copy_at 0 positions rules
  end

(* A rule with neither variable cells nor Skolem names can be used
   directly. Classify templates on their first ordinary cache hit. *)
fun plan_copies rules =
  let
    fun shareable (Var _) = false
      | shareable (Skolem _) = false
      | shareable (Const (_, args)) = List.all shareable args
      | shareable (Abs (_, body)) = shareable body
      | shareable (left $ right) = shareable left andalso shareable right
      | shareable _ = true
    fun shareable_rule ({pattern, premises, ...} : tableau_rule) =
      shareable pattern andalso List.all (List.all shareable) premises

    fun collect _ _ [] [] = ShareAll
      | collect _ false _ [] = CopyAll
      | collect _ true indices [] = CopyAt (List.rev indices)
      | collect index shared indices (rule :: rest) =
          if shareable_rule rule then collect (index + 1) true indices rest
          else collect (index + 1) shared (index :: indices) rest
  in
    collect 0 false [] rules
  end

fun acquireWith (monitor as {candidate, conversion, checkpoint}) measured
      cache claset safe vars formula use_templates =
  case cachedWith measured checkpoint cache safe vars formula of
      Cached rules => use_templates rules
    | Uncached primary =>
        let
          val tagged = candidatesMeasured monitor measured claset safe formula
          val _ =
            if measured then
              appMeasured checkpoint (fn _ => candidate ()) tagged
            else ()
          fun convert (_, (is_elim, theorem)) =
            let
              val _ = checkpoint ()
              val _ = conversion ()
              val result =
                if is_elim then
                  convertElimMeasured checkpoint cache vars theorem
                else
                  SOME
                    (convertIntroMeasured checkpoint cache vars theorem)
            in
              result
            end
          val rules =
            (* Candidates are sorted by weight. Unsafe rules have no
               pseudo-rules to insert between weight classes. *)
            if not measured andalso not safe then
              List.mapPartial convert tagged
            else
              let
                fun weight_at_most_one ({weight, ...} : clasetRules.tag, _) =
                  weight <= 1
                (* Ordinary candidates are sorted by weight. Share the
                   suffix beyond the pseudo-rule insertion point. *)
                fun split [] = ([], [])
                  | split (items as item :: rest) =
                      if weight_at_most_one item then
                        let val (early, late) = split rest
                        in (item :: early, late) end
                      else ([], items)
                val (early, late) =
                  if measured then
                    partitionMeasured checkpoint weight_at_most_one tagged
                  else split tagged
                val early_rules = mapPartialMeasured checkpoint convert early
                val late_rules = mapPartialMeasured checkpoint convert late
              in
                if safe then
                  appendMeasured checkpoint early_rules
                    (appendMeasured checkpoint
                       (pseudoRulesMeasured checkpoint cache vars formula)
                       late_rules)
                else appendMeasured checkpoint early_rules late_rules
              end
          val _ = checkpoint ()
          val templates =
            if not measured andalso null rules then empty_templates
            else
              let
                val copies =
                  copyRulesWith checkpoint measured cache vars formula false
                    CopyAll rules
                val copy_plan =
                  if measured then unshared_templates
                  else Portable.HOLSusp.delay (fn () => plan_copies copies)
              in
                {rules = copies, copy_plan = copy_plan}
              end
          (* The primary key is stable across variable assignments. *)
          val _ = remember cache primary safe vars formula templates
        in
          rules
        end

fun acquireRulesWith (monitor as {checkpoint, ...} : monitor) measured
      cache claset safe vars formula =
  acquireWith monitor measured cache claset safe vars formula
    (fn {rules, copy_plan} =>
      let val plan = if measured then CopyAll
                     else Portable.HOLSusp.force copy_plan
      in
        case plan of
            ShareAll => rules
          | _ =>
              copyRulesWith checkpoint measured cache vars formula true
                plan rules
      end)

(* Candidate lookup recognizes the shared no-op as the unmetered query. *)
val plain_monitor =
  {candidate = fn () => (), conversion = fn () => (),
   checkpoint = listUtil.no_checkpoint}

fun acquire cache claset safe vars formula =
  acquireRulesWith plain_monitor false cache claset safe vars formula

fun safeRules cache claset vars formula =
  acquire cache claset true vars formula

fun unsafeRules cache claset vars formula =
  acquire cache claset false vars formula

(* Deferring a formula needs only the presence of rules.  A cache miss
   populates the same templates as an ordinary acquisition. *)
fun hasUnsafeRules cache claset vars formula =
  not (null (acquireWith plain_monitor false cache claset false vars
    formula #rules))

fun safeRulesMeasured monitor cache claset vars formula =
  acquireRulesWith monitor true cache claset true vars formula

fun unsafeRulesMeasured monitor cache claset vars formula =
  acquireRulesWith monitor true cache claset false vars formula

(* The tableau premises are the stored rule's minor premises: conversion
   takes the major premise of an elimination out of the list and leaves it
   as the rule's pattern.  A rotation of the premises therefore fixes the
   elimination's major premise and permutes the rest. *)
fun rotate index items =
  List.drop (items, index) @ List.take (items, index)

fun rotatePremises index
      (rule as {origin, pattern, premises, hidden_assumptions}
         : tableau_rule) =
  if index = 0 then SOME rule
  else
    case origin of
        Stored {is_elim, theorem} =>
          let
            val kind = if is_elim then clasetRules.Elim else clasetRules.Intro
            val minors = List.length premises
            val offset = if is_elim then 1 else 0
            val order =
              List.tabulate (offset, fn position => position) @
              map (fn position => position + offset)
                (rotate index (List.tabulate (minors, fn p => p)))
          in
            SOME
              {origin =
                 Stored
                   {is_elim = is_elim,
                    theorem =
                      clasetRules.PERMUTE_PREMISES_RULE kind order theorem},
               pattern = pattern,
               premises = rotate index premises,
               hidden_assumptions = rotate index hidden_assumptions}
          end
      | _ => NONE

end
