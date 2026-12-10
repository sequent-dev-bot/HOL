structure Refute_ModelFinder_Assign :> Refute_ModelFinder_Assign =
struct
  open HolKernel boolLib

  structure MFH = Refute_ModelFinder_HOL
  structure MFN = Refute_ModelFinder_Names

  datatype pattern = Wild | Con of term * pattern list

  (* [row]: the left side's patterns, for a clause with no premise, no
     repeated variable and no literal; [proper]: per parameter, what the
     variables strictly inside its pattern were bound to, through
     constructors of inductive datatypes only. *)
  type clause =
    {head : term, condition : term, right : term, source : term,
     row : pattern list option, proper : term list list}

  exception Unusable

  fun inductive_step constructor =
    MFH.is_pair_constructor constructor orelse
    MFH.is_suc_constructor constructor orelse
    MFH.is_datatype_constructor constructor

  datatype mode = Exact | Compat | Within

  val modes = [(Exact, "assign"), (Compat, "assign_compat"),
               (Within, "assign_within")]

  fun mk_assign mode term =
    let val ty = type_of term
    in
      mk_comb (mk_thy_const {Thy = "refute", Name = assoc mode modes,
                             Ty = ty --> ty}, term)
    end

  fun dest_assign term =
    case total dest_comb term of
        SOME (function, argument) =>
          Option.map (fn (mode, _) => (mode, argument))
            (List.find (fn (_, Name) =>
               MFH.is_named_const {Thy = "refute", Name = Name} function)
               modes)
      | NONE => NONE

  (* The constants the translation reads by the scope, not by their HOL
     meaning. *)
  fun is_marker term =
    List.exists (fn name =>
        MFH.is_named_const {Thy = "refute", Name = name} term)
      (["unknown", "is_unknown", "definite", "sound_definite"] @
       map #2 modes)

  fun mem term terms = List.exists (aconv term) terms

  (* An abstraction's body, its bound variable renamed apart from every
     other variable. *)
  fun opened abstraction =
    let val (variable, body) = dest_abs abstraction
    in subst [variable |-> genvar (type_of variable)] body end

  fun conjoin terms =
    case List.filter (not o aconv T) terms of
        [] => T
      | useful => list_mk_conj useful

  fun split_clause clause =
    let
      val (variables, body) = strip_forall clause
      val (premises, conclusion) = strip_imp_only body
      val (left, right) = dest_eq conclusion
      val (head, arguments) = strip_comb left
    in
      (variables, premises, head, arguments, right)
    end

  fun clause_arity clause = length (#4 (split_clause clause))

  fun parameters head arity =
    Lib.mapi (fn index => fn ty => MFN.mk_param_var index ty)
      (List.take (#1 (strip_fun (type_of head)), arity))

  fun clause_of context schematic arity clause =
    let
      val (variables, premises, head, arguments, right) = split_clause clause
      val missing = List.drop (#1 (strip_fun (type_of head)), length arguments)
      val extra = List.take (missing, arity - length arguments)
      val extras = List.foldl (fn (ty, made) =>
        made @ [variant (made @ all_vars clause) (mk_var ("x", ty))]) [] extra
      (* Preprocessing leaves a clause's schematic variables free. *)
      val clause_vars =
        variables @ extras @ List.filter schematic (free_vars clause)
      val params = parameters head arity
      fun match descends (pattern, value) (bound, tests, proper, pure) =
        if mem pattern clause_vars then
          case List.find (aconv pattern o #1) bound of
              SOME (_, previous) =>
                ((bound, tests @ [mk_eq (value, previous)], proper, false),
                 Wild)
            | NONE =>
                (((pattern, value) :: bound, tests,
                  if descends = SOME true then value :: proper else proper,
                  pure), Wild)
        else
          case MFH.destructible_constructor pattern of
              SOME (constructor, subpatterns) =>
                let
                  val test = MFH.discriminate_value context constructor value
                  fun step ((index, subpattern), (state, made)) =
                    let
                      val selected = MFH.select_nth_constr_arg context
                        constructor value index (type_of subpattern)
                      val (state', made') =
                        match (SOME (getOpt (descends, true) andalso
                                     inductive_step constructor))
                          (subpattern, selected) state
                    in
                      (state', made @ [made'])
                    end
                  val (state', subrows) =
                    List.foldl step
                      ((bound, tests @ [test], proper, pure), [])
                      (Lib.enumerate 0 subpatterns)
                in
                  (state', Con (constructor, subrows))
                end
            | NONE =>
                if List.exists (fn variable => free_in variable pattern)
                     clause_vars then raise Unusable
                else ((bound, tests @ [mk_eq (value, pattern)], proper, false),
                      Wild)
      fun column ((pattern, value), ((bound, tests, _, pure), row,
                                      proper_sets)) =
        let
          val ((bound', tests', proper', pure'), made) =
            match NONE (pattern, value) (bound, tests, [], pure)
        in
          ((bound', tests', [], pure'), row @ [made], proper_sets @ [proper'])
        end
      val ((bound, tests, _, pure), row, proper) =
        List.foldl column (([], [], [], null premises), [], [])
          (ListPair.zip (arguments @ extras, params))
      val substitution =
        map (fn (variable, value) => variable |-> value) bound
      val condition =
        conjoin (tests @ map (subst substitution) premises)
      val right' =
        subst substitution (MFH.s_betapplys (right, extras))
    in
      if List.exists (fn variable =>
           free_in variable condition orelse free_in variable right')
           clause_vars
      then NONE
      else
        SOME {head = head, condition = condition, right = right',
              source = clause, row = if pure then SOME row else NONE,
              proper = proper}
    end
    handle Unusable => NONE
         | HOL_ERR _ => NONE

  (* Whether the rows match every tuple of values of [tys]: a column with a
     constructor is split by the constructors of its type, which must be
     known. *)
  fun covers context tys rows =
    case tys of
        [] => not (null rows)
      | ty :: rest =>
          if null rows then false
          else if List.all (fn row => case hd row of Wild => true
                                                   | Con _ => false) rows
          then covers context rest (map tl rows)
          else
            let
              val constructors =
                MFH.constructors_for context ty handle HOL_ERR _ => []
              fun case_of constructor =
                let
                  val argument_tys = MFH.constructor_arg_types constructor
                  fun specialize row =
                    case hd row of
                        Wild => SOME (map (fn _ => Wild) argument_tys @ tl row)
                      | Con (other, subrows) =>
                          if same_const other constructor
                          then SOME (subrows @ tl row) else NONE
                in
                  covers context (argument_tys @ rest)
                    (List.mapPartial specialize rows)
                end
            in
              not (null constructors) andalso List.all case_of constructors
            end

  fun assignment context head arity (clauses : clause list) =
    let
      val params = parameters head arity
      val left = list_mk_comb (head, params)
      (* When the rows match every tuple, the last row's clause takes what
         reaches it, and the clauses after it are never reached. *)
      fun from_last_row ((clause : clause) :: earlier) =
            if Option.isSome (#row clause) then (rev earlier, #right clause)
            else from_last_row earlier
        | from_last_row [] = raise Unusable
      val (chain, final) =
        if covers context (map type_of params) (List.mapPartial #row clauses)
        then from_last_row (rev clauses)
        else (clauses, MFH.unknown_value (type_of left))
      val body = List.foldr (fn ({condition, right, ...}, rest) =>
        if aconv condition T then right else mk_cond (condition, right, rest))
        final chain
    in
      list_mk_forall (params, mk_eq (left, mk_assign Exact body))
    end

  (* The graph *)

  datatype key = Predicate of string | Item of term

  fun key_compare (Predicate a, Predicate b) = String.compare (a, b)
    | key_compare (Predicate _, Item _) = LESS
    | key_compare (Item _, Predicate _) = GREATER
    | key_compare (Item a, Item b) = Term.compare (a, b)

  fun is_helper term =
    case total dest_var term of
        SOME (name, _) =>
          MFN.is_unrolled_name name orelse MFN.is_base_name name orelse
          MFN.is_step_name name orelse MFN.is_ubfp_name name orelse
          MFN.is_lbfp_name name
      | NONE => false

  fun key_of context term =
    if is_helper term orelse
       (is_const term andalso MFH.is_raw_inductive_pred context term)
    then
      let val {Thy, Name} = MFH.original_const_key term
      in Predicate (Thy ^ "$" ^ Name) end
    else Item term

  fun is_fixpoint_head context term =
    case key_of context term of Predicate _ => true | Item _ => false

  type node =
    {key : key, clauses : clause list, properties : term list,
     fixed : term list}

  (* For the structural branch: a component member's assignment, and a call
     between members with what it passes in each column of its callee. *)
  type member =
    {params : term list, columns : int list,
     fixed_param : int -> term option, clauses : clause list,
     fixed : term list}
  type passed = {column : int, proper : int list, chained : int list}
  type call = {caller : int, callee : int, passed : passed list}

  fun components successors count =
    let
      val indices = List.tabulate (count, I)
      val graph = List.foldl (fn (index, graph) =>
        Int_Graph.new_node (index, ()) graph) Int_Graph.empty indices
    in
      Int_Graph.strong_conn (List.foldl (fn (index, graph) =>
        List.foldl (fn (successor, graph) =>
          Int_Graph.add_edge (index, successor) graph) graph
          (successors index)) graph indices)
    end

  (* The edges of one simple cycle among nodes [0, count). *)
  fun cycle_of edges count =
    let
      fun successors node =
        List.mapPartial (fn (from, to) =>
          if from = node then SOME to else NONE) edges
      fun walk component path node =
        if Lib.mem node path then
          let
            val cycle = rev (List.take (path,
              Lib.index (fn other => other = node) path + 1))
          in
            ListPair.zip (cycle, tl cycle @ [node])
          end
        else
          walk component (node :: path)
            (valOf (List.find (fn next => Lib.mem next component)
                      (successors node)))
    in
      case List.find (op =) edges of
          SOME edge => SOME [edge]
        | NONE =>
            case List.find (fn component => length component > 1)
                   (components successors count) of
                SOME (component as first :: _) =>
                  SOME (walk component [] first)
              | _ => NONE
    end

  fun arity_of predicate = length (#1 (strip_fun (type_of predicate)))

  (* Constructors whose values are distinct and injective alike in HOL and
     in the model. *)
  fun is_free_constructor function =
    is_const function andalso
    (aconv function T orelse aconv function F orelse
     same_const function numSyntax.zero_tm orelse inductive_step function)

  fun free_application term =
    let val (function, arguments) = strip_comb term
    in
      if is_free_constructor function then SOME (function, arguments)
      else NONE
    end

  fun is_free_pattern term =
    is_var term orelse numSyntax.is_numeral term orelse
    can stringSyntax.fromHOLchar term orelse
    (case free_application term of
         SOME (_, arguments) => List.all is_free_pattern arguments
       | NONE => false)

  fun proved_unequal left right =
    null (free_vars left) andalso null (free_vars right) andalso
    (let val theorem = computeLib.EVAL_CONV (mk_eq (left, right))
     in aconv (rhs (concl theorem)) F andalso Refute_Util.trusted theorem end
     handle HOL_ERR _ => false)

  fun is_refuted guard =
    is_neg guard andalso
    let val equation = dest_neg guard
    in is_eq equation andalso aconv (lhs equation) (rhs equation) end

  (* Two argument lists compared position by position, each side read
     under the bindings so far: NONE on a clash at any position, which
     further bindings cannot undo; else the bindings, unless a pair
     neither binds, matches nor clashes or a binding fails the occurs
     check, which raises [Unusable]. *)
  fun unify bindable pairs =
    let
      fun bindable_var term = is_var term andalso mem term bindable
      fun bind (sigma, unknown) variable term =
        if free_in variable term then (sigma, true)
        else
          (map (fn {redex, residue} =>
             redex |-> subst [variable |-> term] residue) sigma @
           [variable |-> term], unknown)
      fun compare (sigma, unknown) [] = (SOME sigma, unknown)
        | compare (sigma, unknown) ((left, right) :: rest) =
            let
              val left = subst sigma left
              val right = subst sigma right
            in
              if aconv left right then compare (sigma, unknown) rest
              else if bindable_var left then
                compare (bind (sigma, unknown) left right) rest
              else if bindable_var right then
                compare (bind (sigma, unknown) right left) rest
              else
                case (free_application left, free_application right) of
                    (SOME (c1, a1), SOME (c2, a2)) =>
                      if aconv c1 c2 then
                        compare (sigma, unknown)
                          (ListPair.zip (a1, a2) @ rest)
                      else (NONE, unknown)
                  | _ =>
                      if proved_unequal left right then (NONE, unknown)
                      else compare (sigma, true) rest
            end
    in
      case compare ([], false) pairs of
          (NONE, _) => NONE
        | (sigma, false) => sigma
        | (_, true) => raise Unusable
    end

  local
    val replace_constants = PURE_REWRITE_CONV
      [refuteTheory.FEMPTY_fempty', refuteTheory.FUPDATE_eq_fupdate',
       refuteTheory.FDOM_eq_fdom']
    fun pair_case_conv term =
      let val {pairtm, ...} = pairSyntax.dest_pair_case term
      in
        (REWR_CONV (if pairSyntax.is_pair pairtm then pairTheory.pair_case_thm
                    else pairTheory.pair_CASE_def) THENC
         TRY_CONV (RATOR_CONV BETA_CONV THENC TRY_CONV BETA_CONV)) term
      end
    (* What the case compilation drops: an implication of [T], and [T]
       in a conjunction. *)
    val implies_truth = GEN_ALL (el 2 (CONJUNCTS (SPEC_ALL IMP_CLAUSES)))
    val truth_and = GEN_ALL (el 1 (CONJUNCTS (SPEC_ALL AND_CLAUSES)))
    val and_truth = GEN_ALL (el 2 (CONJUNCTS (SPEC_ALL AND_CLAUSES)))
    fun num_case_conv term =
      let val (_, _, e) = numSyntax.dest_num_case term
      in
        (if aconv e numSyntax.zero_tm then
           REWR_CONV (CONJUNCT1 arithmeticTheory.num_case_def)
         else if numSyntax.is_suc e then
           REWR_CONV (CONJUNCT2 arithmeticTheory.num_case_def) THENC
           TRY_CONV BETA_CONV
         else if type_of term = bool then
           REWR_CONV refuteTheory.num_case_bool THENC
           LAND_CONV (RAND_CONV (TRY_CONV BETA_CONV)) THENC
           TRY_CONV (LAND_CONV (REWR_CONV implies_truth)) THENC
           TRY_CONV (RAND_CONV (REWR_CONV implies_truth)) THENC
           TRY_CONV (REWR_CONV truth_and ORELSEC REWR_CONV and_truth)
         else
           REWR_CONV refuteTheory.num_case_unfold THENC
           RAND_CONV (TRY_CONV BETA_CONV)) term
      end
    (* Bottom-up, as [REDEPTH_CONV], except at a case applied to more
       arguments than its arity: its arguments first, then the case, and
       the application to each extra argument beta-reduced, as the clauses
       hold it. *)
    fun clause_form_conv compiles_num =
      let
        val case_conv =
          if compiles_num then pair_case_conv ORELSEC num_case_conv
          else pair_case_conv
        fun case_arity head =
          if same_const head pairSyntax.pair_case_tm then SOME 2
          else if compiles_num andalso same_const head numSyntax.num_case_tm
          then SOME 3
          else NONE
        fun arguments_conv term =
          if is_comb term then
            (RATOR_CONV arguments_conv THENC RAND_CONV depth) term
          else ALL_CONV term
        and applied extra term =
          if extra = 0 then case_conv term
          else (RATOR_CONV (applied (extra - 1)) THENC TRY_CONV BETA_CONV) term
        and depth term =
          let
            val (head, arguments) = strip_comb term
            val extra = case case_arity head of
                            SOME arity => length arguments - arity
                          | NONE => 0
          in
            if extra > 0 then
              (arguments_conv THENC TRY_CONV (applied extra THENC depth)) term
            else (SUB_CONV depth THENC TRY_CONV (case_conv THENC depth)) term
          end
      in
        depth
      end
  in
    (* [term] with its pair cases, and its [num] cases when [num]'s entry
       is the canonical one, in the clauses' compiled form, and [FEMPTY],
       [FUPDATE] and [FDOM] as the clauses' replacement constants, by a
       kernel theorem. *)
    fun in_clause_form term =
      let
        val compiles_num =
          case Refute_TypeBase.fetch numSyntax.num of
              SOME info => MFH.canonical_num_entry info
            | NONE => false
        val theorem = QCONV (clause_form_conv compiles_num THENC
          replace_constants) term
        val replacement = rhs (concl theorem)
      in
        if Refute_Util.trusted theorem andalso
           List.all (fn variable => free_in variable term)
             (free_vars replacement)
        then replacement else raise Unusable
      end
  end

  (* The equations [e = C s] that [guards] hold through the tool's testers
     at [e]: the tester of C or the negated tester of every other
     constructor of C's datatype; for [SUC] the negated tester of [0]. *)
  fun read_equations context guards e =
    let
      fun holds guard = mem guard guards
      fun equation constructor =
        mk_eq (e, list_mk_comb (constructor,
          Lib.mapi (fn index => fn ty =>
            MFH.select_nth_constr_arg context constructor e index ty)
            (MFH.constructor_arg_types constructor)))
    in
      if type_of e = numSyntax.num then
        if holds (mk_neg (mk_eq (numSyntax.zero_tm, e))) orelse
           holds (mk_neg (mk_eq (e, numSyntax.zero_tm)))
        then [equation numSyntax.suc_tm] else []
      else
        let
          val constructors = MFH.constructors_for context (type_of e)
          fun tested constructor =
            MFH.discriminate_value context constructor e
          fun read constructor =
            (MFH.is_pair_constructor constructor orelse
             MFH.is_datatype_constructor constructor) andalso
            (holds (tested constructor) orelse
             List.all (fn other => same_const other constructor orelse
                         holds (mk_neg (tested other))) constructors)
        in
          map equation (List.filter read constructors)
        end
    end
    handle HOL_ERR _ => []

  (* Inside out, a record's field accessor or update function at a term
     [e] of a type with one constructor, where no variable a binder around
     [e] binds, read at [e]'s equation [e = C s] and reduced by the type's
     own accessor or update theorem, an abstraction's application to the
     field then beta-reduced once. *)
  fun opened_records context =
    let
      fun field_function term =
        let
          val (operator, record) = dest_comb term
        in
          case Refute_TypeBase.fetch (type_of record) of
              NONE => NONE
            | SOME info =>
                let
                  val fields = map #2 (TypeBasePure.fields_of info)
                  fun among select candidate =
                    List.exists (same_const candidate o select) fields
                in
                  if among #accessor operator then
                    SOME (operator, NONE, record, info)
                  else if is_comb operator andalso
                          among #fupd (rator operator) then
                    SOME (operator, SOME (rand operator), record, info)
                  else NONE
                end
        end
      fun opened around (operator, update, record, info) =
        let
          val _ = case MFH.constructors_for context (type_of record) of
                      [_] => ()
                    | _ => raise Unusable
          val _ = if List.exists (fn variable => free_in variable record)
                       around
                  then raise Unusable else ()
          val constructed = case read_equations context [] record of
                                [equation] => rhs equation
                              | _ => raise Unusable
          val theorems = List.filter Refute_Util.trusted
            (TypeBasePure.accessors_of info @ TypeBasePure.updates_of info)
          val reduced = rhs (concl
            (FIRST_CONV (map REWR_CONV theorems)
               (mk_comb (operator, constructed))))
        in
          case update of
              SOME function =>
                if is_abs function then
                  let
                    val (_, fields) = strip_comb constructed
                    val (_, updated) = strip_comb reduced
                    val index = Lib.index (not o uncurry aconv)
                      (ListPair.zip (fields, updated))
                  in
                    rhs (concl (funpow (length updated - 1 - index) RATOR_CONV
                      (RAND_CONV BETA_CONV) reduced))
                  end
                else reduced
            | NONE => reduced
        end
      fun walk around term =
        if is_abs term then
          let val (variable, body) = dest_abs term
          in mk_abs (variable, walk (variable :: around) body) end
        else if is_comb term then
          let
            val term = mk_comb (walk around (rator term),
                                walk around (rand term))
          in
            case field_function term of
                SOME parts =>
                  (opened around parts handle HOL_ERR _ => term
                                            | Unusable => term)
              | NONE => term
          end
        else term
    in
      walk []
    end

  (* [theta] extended over [bindable] so that [left] and [right] become
     the same term. *)
  fun unified bindable theta (left, right) =
    let
      val left = subst theta left
      val right = subst theta right
      val env = Unify.simp_unify_terms
        (List.filter (fn variable => not (mem variable bindable))
           (free_varsl [left, right])) left right
    in
      if List.all (fn {redex, residue} =>
           mem redex bindable) env andalso
         aconv (subst env left) (subst env right)
      then
        SOME (map (fn {redex, residue} => redex |-> subst env residue) theta @
              env)
      else NONE
    end
    handle HOL_ERR _ => NONE

  fun follows context theorem keys (members : (term * clause list) list) =
    let
      val ordered = map (fn key =>
        case List.filter (fn (member, _) =>
               let val {Thy, Name, ...} = dest_thy_const member
               in {Thy = Thy, Name = Name} = key end) members of
            [member] => member
          | _ => raise Unusable) keys
      val _ = if length (mk_set keys) = length keys then ()
              else raise Unusable
      val predicates = #1 (strip_forall (concl theorem))
      val _ = if length predicates = length ordered then ()
              else raise Unusable
      fun target (member, _) predicate =
        let val count = length (#1 (strip_fun (type_of predicate)))
        in
          list_mk_fun
            (List.take (#1 (strip_fun (type_of member)), count), bool)
        end
      val theta = Type.match_type
        (list_mk_fun (map type_of predicates, bool))
        (list_mk_fun (ListPair.map (fn (member, predicate) =>
           target member predicate) (ordered, predicates), bool))
      val predicate_tyvars =
        List.concat (map (type_vars o type_of) predicates)
      val _ =
        if List.all (fn tv => List.exists (fn other => other = tv)
             predicate_tyvars) (type_vars_in_term (concl theorem))
        then () else raise Unusable
      val instantiated = inst theta (concl theorem)
      val (predicates, matrix) = strip_forall instantiated
      val member_terms = map #1 ordered
      val used = ref (predicates @ all_vars matrix @
        List.concat (map (fn (_, clauses) =>
          List.concat (map (all_vars o #source) clauses)) ordered))
      fun apart term =
        if is_comb term then mk_comb (apart (rator term), apart (rand term))
        else if is_abs term then
          let
            val (bound, body) = dest_abs term
            val fresh = variant (!used) bound
          in
            used := fresh :: !used;
            mk_abs (fresh, apart (subst [bound |-> fresh] body))
          end
        else term
      val (antecedent, conclusion) = dest_imp (apart matrix)
      fun pair_variables term =
        if is_var term then [term]
        else
          let val (first, second) = pairSyntax.dest_pair term
          in pair_variables first @ pair_variables second end
      fun concluded conjunct =
        let
          val (variables, body) = strip_forall conjunct
          val (head, arguments) = strip_comb body
          val occurring = List.concat (map pair_variables arguments)
        in
          if mem head predicates andalso
             length arguments = arity_of head andalso
             length occurring = length variables andalso
             List.all (fn variable => mem variable occurring) variables
          then head else raise Unusable
        end
      val heads = map concluded (strip_conj conclusion)
      val _ = if length heads = length predicates andalso
                 List.all (fn predicate => mem predicate heads) predicates
              then () else raise Unusable
      fun is_member term = mem term member_terms
      fun mentions_member term = can (find_term is_member) term
      fun in_form term =
        let val next = in_clause_form (opened_records context term)
        in if aconv next term then term else in_form next end
      fun mentions_predicate term =
        List.exists (fn predicate => free_in predicate term) predicates
      fun predicate_application term =
        let val (head, arguments) = strip_comb term
        in
          if mem head predicates andalso
             not (List.exists mentions_predicate arguments)
          then (head, arguments) else raise Unusable
        end
      fun parse_hypothesis hypothesis =
        let
          val (bound, inner) = strip_forall hypothesis
          val (guards, conclusion) = strip_imp_only inner
          val guards = List.concat (map strip_conj guards)
          val _ = if List.exists mentions_predicate guards then raise Unusable
                  else ()
        in
          (bound, guards, predicate_application conclusion)
        end
      fun parse_step step =
        let
          val (variables, inner) = strip_forall step
          val (hypotheses, conclusion) =
            if is_imp_only inner then
              let val (left, right) = dest_imp inner
              in (map parse_hypothesis (strip_conj left), right) end
            else ([], inner)
          val (head, patterns) = predicate_application conclusion
        in
          if List.all is_free_pattern patterns
          then (variables, hypotheses, (head, patterns)) else raise Unusable
        end
      val steps = map parse_step (strip_conj antecedent)
      fun predicate_of member =
        #2 (valOf (List.find (aconv member o #1)
          (ListPair.zip (member_terms, predicates))))
      fun clause_follows member ({source, ...} : clause) =
        let
          val (_, premises, _, arguments, right) = split_clause source
          val predicate = predicate_of member
          val clause_variables = free_varsl (right :: premises @ arguments)
          fun walk guards term =
            if is_cond term then
              let val (test, yes, no) = dest_cond term
              in
                walk guards test @ walk (strip_conj test @ guards) yes @
                walk (mk_neg test :: guards) no
              end
            else if is_imp_only term then
              let val (antecedent, consequent) = dest_imp term
              in
                walk guards antecedent @
                walk (strip_conj antecedent @ guards) consequent
              end
            else
              let val (function, call_arguments) = strip_comb term
              in
                if is_member function then
                  if length call_arguments =
                     arity_of (predicate_of function)
                  then
                    (function, call_arguments, guards) ::
                    List.concat (map (walk guards) call_arguments)
                  else raise Unusable
                else
                  (if is_abs function then walk guards (opened function)
                   else []) @
                  List.concat (map (walk guards) call_arguments)
              end
          fun tie (variables, hypotheses, (head, patterns)) =
            not (aconv head predicate) orelse
            length patterns = length arguments andalso
            case unify (variables @ clause_variables)
                   (ListPair.zip (patterns, arguments)) of
                NONE => true
              | SOME sigma =>
                  let
                    val premises = map (subst sigma) premises
                    val conditions = List.concat (map strip_conj premises)
                    fun hypothesis_covers (callee, call_arguments, allowed)
                          (bound, hyp_guards, (hyp_head, hyp_arguments)) =
                      aconv hyp_head (predicate_of callee) andalso
                      let
                        val originals = map (subst sigma) hyp_arguments
                        val pattern =
                          list_mk_comb (hyp_head, map in_form originals)
                        val (call_subst, call_types) = match_terml []
                          (HOLset.addList (empty_varset,
                             List.filter (fn variable =>
                               not (mem variable bound)) (free_vars pattern)))
                          pattern (list_mk_comb (hyp_head, call_arguments))
                        val guards =
                          map (subst call_subst o subst sigma) hyp_guards
                        val unfixed = List.filter (fn variable =>
                          not (List.exists (aconv variable o #redex)
                                 call_subst)) bound
                        fun ground unfixed term =
                          not (List.exists (fn variable =>
                                 free_in variable term) unfixed)
                        (* A guard, in the clauses' form once instantiated,
                           holds as [t = t], as one of [allowed] or as an
                           equation they hold by a tester. *)
                        fun options unfixed theta guard =
                          let val guard = in_form (subst theta guard)
                          in
                            (if is_eq guard then
                               (lhs guard, rhs guard) ::
                               (if ground unfixed (lhs guard)
                                then map (fn equation => (guard, equation))
                                       (read_equations context allowed
                                          (lhs guard))
                                else [])
                             else []) @
                            map (fn guard' => (guard, guard')) allowed
                          end
                        (* One instance of the unfixed variables for every
                           guard: ground guards first, then each order.  A
                           guard that is a conjunction in the clauses' form
                           is discharged conjunct by conjunct, and one that
                           is [?z. g] is also met by its conjuncts with [z]
                           unfixed. *)
                        fun discharged unfixed theta [] = true
                          | discharged unfixed theta guards =
                              let
                                val solve = unified unfixed
                                fun opened guard rest =
                                  let
                                    val (quantified, body) = strip_exists
                                      (in_form (subst theta guard))
                                    val fresh =
                                      map (genvar o type_of) quantified
                                  in
                                    not (null quantified) andalso
                                    discharged (fresh @ unfixed) theta
                                      (strip_conj (subst (ListPair.map op|->
                                         (quantified, fresh)) body) @ rest)
                                  end
                                fun split guard rest =
                                  case strip_conj (in_form (subst theta guard))
                                   of parts as _ :: _ :: _ =>
                                        discharged unfixed theta (parts @ rest)
                                    | _ => false
                                fun try_guards _ [] = false
                                  | try_guards previous (guard :: remaining) =
                                      let
                                        val rest =
                                          List.revAppend (previous, remaining)
                                      in
                                        List.exists (fn pair =>
                                          case solve theta pair of
                                              SOME theta' =>
                                                discharged unfixed theta' rest
                                            | NONE => false)
                                          (options unfixed theta guard) orelse
                                        split guard rest orelse
                                        opened guard rest orelse
                                        try_guards (guard :: previous)
                                          remaining
                                      end
                              in
                                case List.partition
                                       (ground unfixed o subst theta) guards of
                                    (first :: rest, others) =>
                                      let val remaining = rest @ others
                                      in
                                        split first remaining orelse
                                        (Option.isSome (Lib.get_first
                                           (fn pair => solve theta pair)
                                           (options unfixed theta first))
                                         andalso
                                         discharged unfixed theta remaining)
                                        orelse opened first remaining
                                      end
                                  | ([], others) => try_guards [] others
                              end
                      in
                        null call_types andalso discharged unfixed [] guards
                      end handle HOL_ERR _ => false
                    fun tested guard =
                      let
                        val guard = if is_neg guard then dest_neg guard
                                    else guard
                      in
                        if is_eq guard then [lhs guard, rhs guard]
                        else if is_comb guard then [rand guard] else []
                      end
                    (* A call's serving guards, with the equations they
                       hold by a tester: the clause's condition conjuncts,
                       only the member-free ones for a call in the
                       condition, and the call's branch guards. *)
                    fun covered serving (callee, call_arguments, guards) =
                      let
                        val allowed = serving @ guards
                        val read =
                          List.concat (map (read_equations context allowed)
                            (List.concat (map tested allowed)))
                      in
                        List.exists (fn guard => is_refuted guard andalso
                          not (mentions_member guard)) allowed orelse
                        List.exists
                          (hypothesis_covers
                             (callee, call_arguments, allowed @ read))
                          hypotheses
                      end
                  in
                    List.all
                      (covered (List.filter (not o mentions_member)
                                  conditions))
                      (List.concat (map (walk []) premises)) andalso
                    List.all (covered conditions) (walk [] (subst sigma right))
                  end
        in
          not (List.exists mentions_member arguments) andalso
          List.all tie steps
        end
    in
      List.all (fn (member, clauses) =>
        List.all (clause_follows member) clauses) ordered
    end

  (* Rewritten clauses: a binder that a call does not pass and a
     condition mentions moves into one existential guard, on the theorem's
     hypotheses and on the clauses, so that branch 3 can read the guard.
     [moved binders conditions arguments] is that binder list and the
     guards. *)
  fun moved binders conditions arguments =
    let
      val dropped = List.filter (fn variable =>
        not (List.exists (free_in variable) arguments) andalso
        List.exists (free_in variable) conditions) binders
      val (inner, outer) = List.partition (fn condition =>
        List.exists (fn variable => free_in variable condition) dropped)
        conditions
    in
      (dropped,
       if null inner then outer
       else outer @ [list_mk_exists (dropped, list_mk_conj inner)])
    end

  fun conjoined theorems term =
    if is_conj term then
      CONJ (conjoined theorems (rand (rator term)))
        (conjoined theorems (rand term))
    else
      case List.find (aconv term o concl) theorems of
          SOME theorem => theorem
        | NONE => raise Unusable

  (* A moved guard's conditions: the guard with only its [dropped]
     binders opened. *)
  fun opened_guard dropped = funpow (length dropped) (#2 o dest_exists)

  (* The guards proved from theorems of the conditions. *)
  fun guards_from conditions dropped guards =
    let
      fun prove guard =
        if is_exists guard andalso not (mem guard (map concl conditions))
        then
          itlist Drule.SIMPLE_EXISTS dropped
            (conjoined conditions (opened_guard dropped guard))
        else conjoined conditions guard
    in
      map prove guards
    end

  fun each_conjunct conv term =
    (if is_conj term then BINOP_CONV (each_conjunct conv) else conv) term

  (* [!b. g ==> P args] equals [!y. g' ==> P args]. *)
  fun hypothesis_conv hypothesis =
    let
      val (bound, inner) = strip_forall hypothesis
      val (antecedents, conclusion) = strip_imp_only inner
      val conditions = List.concat (map strip_conj antecedents)
      val (dropped, guards) =
        moved bound conditions (#2 (strip_comb conclusion))
      val _ =
        if null dropped orelse
           length (op_mk_set aconv bound) <> length bound
        then raise UNCHANGED else ()
      val kept = List.filter (fn variable => not (mem variable dropped)) bound
      val guard = list_mk_conj guards
      val rewritten = list_mk_forall (kept, mk_imp (guard, conclusion))
      val body = opened_guard dropped (List.last guards)
      val forward =
        let
          val known = CONJUNCTS (ASSUME guard) @ CONJUNCTS (ASSUME body)
          val applied = List.foldl (fn (antecedent, theorem) =>
            MP theorem (conjoined known antecedent))
            (SPECL bound (ASSUME hypothesis)) antecedents
          fun choose [] _ theorem = theorem
            | choose (variable :: rest) exists_theorem theorem =
                CHOOSE (variable, exists_theorem)
                  (choose rest (ASSUME (#2 (dest_exists
                     (concl exists_theorem)))) theorem)
        in
          GENL kept (DISCH guard
            (choose dropped (List.last (CONJUNCTS (ASSUME guard))) applied))
        end
      val backward =
        let
          val known = List.concat (map (CONJUNCTS o ASSUME) antecedents)
          val proved = LIST_CONJ (guards_from known dropped guards)
        in
          GENL bound (List.foldr (fn (antecedent, theorem) =>
            DISCH antecedent theorem)
            (MP (SPECL kept (ASSUME rewritten)) proved) antecedents)
        end
    in
      IMP_ANTISYM_RULE (DISCH hypothesis forward) (DISCH rewritten backward)
    end

  val theorem_conv =
    STRIP_QUANT_CONV (LAND_CONV (each_conjunct (STRIP_QUANT_CONV (fn step =>
      if is_imp_only step then LAND_CONV (each_conjunct hypothesis_conv) step
      else raise UNCHANGED))))

  (* Each block of one quantifier over [c /\ a], [c ==> a] or
     [if c then a else F], [c] its leading conditions free of the
     members, gets the guards of [a]'s member calls as an [if] test. *)
  fun guards_conv members term =
    let
      fun member_free term =
        not (List.exists (fn member => free_in member term) members)
      fun calls term =
        let
          val (function, arguments) = strip_comb term
          val inner = List.concat (map calls arguments)
        in
          if mem function members then arguments :: inner
          else if is_abs function then calls (opened function) @ inner
          else inner
        end
      fun leading terms =
        case terms of
            first :: rest =>
              if member_free first then
                let val (conditions, others) = leading rest
                in (first :: conditions, others) end
              else ([], terms)
          | [] => ([], [])
      fun guard_for binders conditions rest =
        let
          val per_call = map (moved binders conditions)
            (List.concat (map calls rest))
          val guards =
            Refute_Util.distinct_terms (List.concat (map #2 per_call))
          val dropped = List.concat (map #1 per_call)
        in
          if null conditions orelse null per_call orelse
             length (op_mk_set aconv binders) <> length binders
          then raise UNCHANGED
          else
            (list_mk_conj guards, fn known =>
               let
                 fun prove guard =
                   case List.find (fn (variables, guards) => mem guard guards)
                          per_call of
                       SOME (variables, _) =>
                         hd (guards_from known variables [guard])
                     | NONE => raise Unusable
               in
                 LIST_CONJ (map prove guards)
               end, dropped)
        end
      fun node existential binders matrix =
        if existential andalso is_cond matrix then
          let
            val (test, yes, no) = dest_cond matrix
            val _ = if aconv no F andalso member_free test then ()
                    else raise UNCHANGED
            val (guard, prove, dropped) =
              guard_for binders (strip_conj test) [yes]
            val _ = if null dropped then raise UNCHANGED else ()
            val known = CONJUNCTS
              (CONJUNCT1 (EQ_MP (SPECL [test, yes]
                 (List.last (CONJUNCTS boolTheory.COND_BOOL_CLAUSES)))
                 (ASSUME matrix)))
          in
            MP (SPECL [matrix, guard] refuteTheory.guard_if_false)
              (DISCH matrix (prove known))
          end
        else if existential then
          let
            val (conditions, others) = leading (strip_conj matrix)
            val (guard, prove, _) =
              guard_for binders conditions others
            val known = CONJUNCTS (ASSUME matrix)
          in
            MP (SPECL [matrix, guard] refuteTheory.guard_if_false)
              (DISCH matrix (prove known))
          end
        else
          let
            val (antecedents, body) = strip_imp_only matrix
            val (conditions, others) =
              leading (List.concat (map strip_conj antecedents))
            val (guard, prove, _) =
              guard_for binders conditions (others @ [body])
            val known = List.concat (map (CONJUNCTS o ASSUME) antecedents)
            val negated = mk_neg guard
            val absurd = MP (NOT_ELIM (ASSUME negated)) (prove known)
          in
            MP (SPECL [matrix, guard] refuteTheory.guard_if_true)
              (DISCH negated (List.foldr (fn (antecedent, theorem) =>
                 DISCH antecedent theorem) (CONTR body absurd) antecedents))
          end
    in
      if is_exists term orelse is_forall term then
        let
          val existential = is_exists term
          val binders =
            #1 (if existential then strip_exists term else strip_forall term)
        in
          STRIP_QUANT_CONV
            (guards_conv members THENC node existential binders) term
        end
      else if is_comb term then COMB_CONV (guards_conv members) term
      else if is_abs term then ABS_CONV (guards_conv members) term
      else raise UNCHANGED
    end

  (* A clause with every premise and its right side rewritten, each by a
     theorem proved with the members as fresh variables. *)
  fun guarded_clause members
        (clause as {head, condition, right, source, row, proper} : clause) =
    if List.exists (can (find_term is_marker)) [condition, right, source]
    then clause
    else
      let
        val (variables, premises, function, arguments, value) =
          split_clause source
        val fresh = map (genvar o type_of) members
        val to_fresh = ListPair.map (op |->) (members, fresh)
        val back = ListPair.map (op |->) (fresh, members)
        fun rewrite term =
          let
            val theorem =
              INST back (QCONV (guards_conv fresh) (subst to_fresh term))
          in
            if Refute_Util.trusted theorem then rhs (concl theorem)
            else raise Unusable
          end
      in
        {head = head, condition = condition, right = right,
         source = list_mk_forall (variables, list_mk_imp (map rewrite premises,
           mk_eq (list_mk_comb (function, arguments), rewrite value))),
         row = row, proper = proper}
      end

  (* [members'] are [members] with their clauses rewritten on the clauses as
     sent, before they were read through originals. *)
  fun guarded context theorem keys members members' =
    let
      val theorem' = CONV_RULE (QCONV theorem_conv) theorem
      fun changed ((_, clauses), (_, clauses')) =
        ListPair.exists (fn (clause : clause, clause' : clause) =>
          not (aconv (#source clause) (#source clause'))) (clauses, clauses')
    in
      (not (aconv (concl theorem) (concl theorem')) orelse
       ListPair.exists changed (members, members')) andalso
      Refute_Util.trusted theorem' andalso
      follows context theorem' keys members'
    end

  datatype induction = Evidence | Rewritten | Schematic | NoEvidence

  (* Branch 3: one registered induction theorem, each clause tied to
     every step; else the same on guarded clauses and a guarded
     theorem. *)
  fun induction context members rewritten =
    case DefnBase.lookup_indn (#1 (hd members)) of
        NONE => NoEvidence
      | SOME (theorem, keys) =>
          if not (null (free_vars (concl theorem))) then Schematic
          else if not (Refute_Util.trusted theorem) orelse
                  length keys <> length members then NoEvidence
          else
            (if follows context theorem keys members then Evidence
             else if guarded context theorem keys members (rewritten ())
             then Rewritten
             else NoEvidence)
            handle HOL_ERR _ => NoEvidence
            | Unusable => NoEvidence
            | Subscript => NoEvidence

  val max_column_choices = 256

  fun recursion_evidence context {assigned, specifications, copies} =
    let
      val table = ref (Redblackmap.mkDict key_compare)
      val nodes = ref ([] : node list)
      fun node_for term =
        let val key = key_of context term
        in
          case Redblackmap.peek (!table, key) of
              SOME index => index
            | NONE =>
                let val index = length (!nodes)
                in
                  table := Redblackmap.insert (!table, key, index);
                  nodes := !nodes @ [{key = key, clauses = [],
                                      properties = [], fixed = []}];
                  index
                end
        end
      fun update index f =
        nodes := Lib.mapi (fn i => fn node =>
          if i = index then f node else node) (!nodes)
      val _ = List.app (fn (head, clauses) =>
        update (node_for head) (fn {key, clauses = old, properties, fixed} =>
          {key = key, clauses = old @ clauses, properties = properties,
           fixed = fixed})) assigned
      val _ = List.app (fn (constant, props) =>
        update (node_for constant) (fn {key, clauses, properties, fixed} =>
          {key = key, clauses = clauses, properties = properties @ props,
           fixed = fixed})) specifications
      val _ = List.app (fn {copy, fixed = terms, ...} =>
        update (node_for copy) (fn {key, clauses, properties, fixed} =>
          {key = key, clauses = clauses, properties = properties,
           fixed = fixed @ terms})) copies
      val nodes = Vector.fromList (!nodes)
      fun occurrences term =
        List.mapPartial (fn candidate =>
          Redblackmap.peek (!table, key_of context candidate))
          (find_terms (fn candidate => is_const candidate orelse
                                       is_var candidate) term)
      fun successors index =
        let
          val {clauses, properties, fixed, ...} = Vector.sub (nodes, index)
          fun from_property prop =
            let
              val others = List.filter (fn other => other <> index)
                (occurrences prop)
              val conclusion =
                #2 (strip_imp (#2 (strip_forall prop)))
              val self =
                case total dest_eq conclusion of
                    SOME (_, right) => mem_index (occurrences right)
                  | NONE => false
            in
              if self then index :: others else others
            end
          and mem_index found = List.exists (fn other => other = index) found
        in
          List.concat (map (fn {condition, right, ...} : clause =>
            occurrences condition @ occurrences right) clauses) @
          List.concat (map from_property properties) @
          List.concat (map occurrences fixed)
        end
      val successor_table = Vector.tabulate (Vector.length nodes, successors)
      fun member_of members term =
        case Redblackmap.peek (!table, key_of context term) of
            SOME index =>
              if List.exists (fn member => member = index) members
              then SOME index else NONE
          | NONE => NONE
      (* Each member call under [term], with its arguments. *)
      fun member_calls members term =
        let
          val (function, arguments) = strip_comb term
          val inner = List.concat (map (member_calls members) arguments)
        in
          if is_abs function then member_calls members (opened function) @ inner
          else if is_const function orelse is_var function then
            case member_of members function of
                SOME callee => (callee, arguments) :: inner
              | NONE => inner
          else inner
        end
      (* Branch 2: a nonempty chosen set of datatype columns per member.
         Each member call is applied through its callee's chosen columns
         and passes in each a chain of selectors of one of the caller's
         chosen parameters: strict when every chain is proper, flat
         otherwise, the flat calls acyclic. *)
      fun descends members =
        let
          fun assignment index : member =
            case Vector.sub (nodes, index) of
                {key = Item _, clauses = clauses as {head, proper, ...} :: _,
                 properties = [], fixed, ...} =>
                  let
                    val arity = length proper
                    val tys = #1 (strip_fun (type_of head))
                    fun fixed_param column =
                      case map (fn {source, ...} : clause =>
                               let val arguments = #4 (split_clause source)
                               in
                                 if column < length arguments
                                 then List.nth (arguments, column)
                                 else raise Unusable
                               end) clauses of
                          first :: rest =>
                            if is_var first andalso List.all (aconv first) rest
                            then SOME first else NONE
                        | [] => NONE
                      handle Unusable => NONE
                  in
                    {params = parameters head arity,
                     columns = List.filter (fn column =>
                       MFH.is_datatype_type (List.nth (tys, column)))
                       (List.tabulate (arity, I)),
                     fixed_param = fixed_param, clauses = clauses,
                     fixed = fixed}
                  end
              | _ => raise Unusable
          val assigned = map assignment members
          fun columns_of member = #columns (List.nth (assigned, member))
          (* A member call, by caller and callee position, with what it
             passes in each callee column it reaches: the caller's columns
             it passes a chain of selectors of, and of those the columns it
             passes a proper chain of. *)
          fun call caller (chain_of, proper_of) (callee, arguments) : call =
            let val callee = Lib.index (fn member => member = callee) members
            in
              {caller = caller, callee = callee,
               passed = List.mapPartial (fn column =>
                 if column < length arguments then
                   let
                     val argument = List.nth (arguments, column)
                     val proper =
                       List.filter (proper_of argument) (columns_of caller)
                   in
                     SOME {column = column, proper = proper,
                           chained = proper @ List.filter (chain_of argument)
                                       (columns_of caller)}
                   end
                 else NONE) (columns_of callee)}
            end
          fun calls_of (caller, {params, fixed_param, clauses, fixed, ...}
                                : member) =
            List.concat (map (fn {condition, right, proper, ...} : clause =>
              map (call caller
                     (fn argument => fn p =>
                        aconv argument (List.nth (params, p)),
                      fn argument => fn p =>
                        mem argument (List.nth (proper, p))))
                (member_calls members condition @ member_calls members right))
              clauses) @
            (* A fixed term has no clause patterns: its calls are flat. *)
            map (call caller
                   (fn argument => fn p =>
                      case fixed_param p of
                          SOME param => aconv argument param
                        | NONE => false,
                    fn _ => fn _ => false))
              (List.concat (map (member_calls members) fixed))
          val calls = List.concat (map calls_of (Lib.enumerate 0 assigned))
          fun reaches choice ({caller, passed, ...} : call) column
                (select : passed -> int list) =
            case List.find (fn ({column = c, ...} : passed) => c = column)
                   passed of
                SOME entry => List.exists (fn p => Lib.mem p (select entry))
                                (Vector.sub (choice, caller))
              | NONE => false
          fun proper_columns choice (call as {callee, ...} : call) =
            List.filter (fn column => reaches choice call column #proper)
              (Vector.sub (choice, callee))
          fun is_flat choice (call as {callee, ...} : call) =
            length (proper_columns choice call) <>
            length (Vector.sub (choice, callee))
          (* The greatest choice below [choice] whose every call passes a
             chain in each of its callee's columns. *)
          fun classify choice =
            let
              val kept = Vector.mapi (fn (member, columns) =>
                List.filter (fn column =>
                  List.all (fn call as {callee, ...} : call =>
                    callee <> member orelse
                    reaches choice call column #chained) calls) columns)
                choice
              fun size columns =
                Vector.foldl (fn (these, total) => total + length these) 0
                  columns
            in
              if size kept = size choice then choice else classify kept
            end
          fun flat_cycle choice =
            cycle_of
              (map (fn {caller, callee, ...} : call => (caller, callee))
                 (List.filter (is_flat choice) calls))
              (length members)
          (* A choice without a flat cycle must make every flat call of
             some edge of the cycle strict, which keeps only the columns
             where each passes a proper chain. *)
          val runs = ref 0
          fun search choice =
            (runs := !runs + 1;
             !runs <= max_column_choices andalso
             let val choice = classify choice
             in
               not (Vector.exists null choice) andalso
               case flat_cycle choice of
                   NONE => true
                 | SOME cycle =>
                     List.exists (fn (from, to) =>
                       let
                         val kept = List.foldl (fn (call, kept) =>
                           List.filter (fn column =>
                             Lib.mem column (proper_columns choice call)) kept)
                           (Vector.sub (choice, to))
                           (List.filter (fn call as {caller, callee, ...}
                                                : call =>
                              caller = from andalso callee = to andalso
                              is_flat choice call) calls)
                       in
                         not (null kept) andalso
                         search (Vector.update (choice, to, kept))
                       end) cycle
             end)
        in
          search (Vector.fromList (map #columns assigned))
        end
        handle Unusable => false
      (* Branch 4: each member's value at its parameters has a codatatype
         type T with the finder's own description. Members occur only in
         right sides, as calls with all their parameters and member-free
         arguments. Each branch of a right side, through [if]s with
         member-free conditions, is member-free, a call, or a constructor
         of T whose fields are, through constructors of T, member-free or
         calls. The calls that are a whole branch are acyclic. *)
      fun corecursive members =
        let
          fun arity index =
            case Vector.sub (nodes, index) of
                {key = Item _, clauses = {proper, ...} :: _,
                 properties = [], ...} => length proper
              | _ => raise Unusable
          fun free term = null (member_calls members term)
          fun call term =
            let val (function, arguments) = strip_comb term
            in
              case member_of members function of
                  SOME callee =>
                    if length arguments = arity callee andalso
                       List.all free arguments
                    then SOME callee else NONE
                | NONE => NONE
            end
          fun constructed constructors ty term =
            let val (function, arguments) = strip_comb term
            in
              type_of term = ty andalso
              List.exists (same_const function) constructors andalso
              List.all (fn field =>
                  free field orelse Option.isSome (call field) orelse
                  constructed constructors ty field) arguments
            end
          (* The callees of the calls that are a whole branch. *)
          fun branch constructors ty term =
            if free term then []
            else
              case call term of
                  SOME callee => [callee]
                | NONE =>
                    case total dest_cond term of
                        SOME (condition, left, right) =>
                          if free condition
                          then branch constructors ty left @
                               branch constructors ty right
                          else raise Unusable
                      | NONE =>
                          if constructed constructors ty term then []
                          else raise Unusable
          fun position member = Lib.index (fn other => other = member) members
          fun edges index =
            let
              val {clauses, ...} = Vector.sub (nodes, index)
              val {head, ...} = hd clauses
              val ty =
                type_of (list_mk_comb (head, parameters head (arity index)))
              val constructors =
                case MFH.builtin_codatatype_constructors ty of
                    SOME constructors => constructors
                  | NONE => raise Unusable
            in
              List.concat (map (fn {condition, right, source, ...} : clause =>
                if free condition andalso
                   List.all free (#4 (split_clause source))
                then
                  map (fn callee => (position index, position callee))
                    (branch constructors ty right)
                else raise Unusable) clauses)
            end
        in
          not (Option.isSome
            (cycle_of (List.concat (map edges members)) (length members)))
        end
        handle Unusable => false
             | HOL_ERR _ => false
      fun fixpoint member_nodes =
        List.all (fn {key = Predicate _, ...} => true | _ => false)
          member_nodes
      fun assigned_heads ({key, clauses, ...} : node) =
        if null clauses then []
        else op_mk_set aconv (map #head clauses)
      fun decide members =
        let
          val member_nodes = map (fn i => Vector.sub (nodes, i)) members
          val heads = List.concat (map assigned_heads member_nodes)
          val self_edge =
            case members of
                [only] => List.exists (fn other => other = only)
                            (Vector.sub (successor_table, only))
              | _ => true
          (* Clauses are read with every copy's call made a call of its
             original, until none is left, as a copy's fixed arguments can
             call another: each copy through its original's theorem at the
             copy's fixed arguments, and a copy of [COND] as the [if] it
             is. *)
          fun read term =
            let
              val term' = List.foldl (fn ({unspecialize, ...}, term) =>
                unspecialize term) term copies
            in
              if aconv term term' then term else read term'
            end
          fun through_originals head clauses =
            map (fn {condition, right, source, row, proper, ...} : clause =>
              {head = head, condition = condition, right = right,
               source = read source, row = row, proper = proper}) clauses
          (* The original a node stands for: itself for an assigned
             constant, its original for a copy. *)
          fun induction_member
                {key = Item term, clauses = clauses as _ :: _,
                 properties = [], fixed = []} =
                if is_const term then (term, (term, clauses))
                else raise Unusable
            | induction_member
                {key = Item term, clauses = clauses as _ :: _,
                 properties = [], fixed = _ :: _} =
                (case List.find (fn {copy, ...} => aconv copy term) copies of
                     SOME {original, ...} => (term, (original, clauses))
                   | NONE => raise Unusable)
            | induction_member _ = raise Unusable
          (* The nodes that stand for one original are one member. *)
          fun merge [] = []
            | merge ((member, clauses) :: rest) =
                let
                  val (same, others) =
                    List.partition (aconv member o #1) rest
                in
                  (member, clauses @ List.concat (map #2 same)) :: merge others
                end
          fun read_group group rewrite =
            merge (map (fn (member, clauses) =>
              (member, through_originals member (rewrite clauses))) group)
          fun by_induction () =
            let
              val (node_heads, group) =
                ListPair.unzip (map induction_member member_nodes)
              (* Move guards while calls still name their copies. *)
              fun rewritten () =
                read_group group (map (guarded_clause node_heads))
            in
              Lib.mem (induction context (read_group group I) rewritten)
                [Evidence, Rewritten]
            end
            handle HOL_ERR _ => false
                 | Unusable => false
        in
          if null heads then NONE
          else
            SOME (heads, fixpoint member_nodes orelse not self_edge orelse
                         descends members orelse by_induction () orelse
                         corecursive members)
        end
      val decided =
        List.mapPartial decide
          (components (fn i => Vector.sub (successor_table, i))
             (Vector.length nodes))
    in
      List.concat (map #1 (List.filter (not o #2) decided))
    end
    handle HOL_ERR _ => map #1 assigned
end
