structure SmtLib_CollectionApplicationAnalysis :>
  SmtLib_CollectionApplicationAnalysis =
struct
  fun member term = List.exists (Term.aconv term)

  (* A conditional's guard selects a producer but cannot supply its value.
     Keep other dependencies, including those in applied arguments and
     abstraction bodies, with their lexical scopes. *)
  fun producer_variables term =
    let
      fun visit bound current variables =
        if Term.is_var current then
          if member current bound orelse member current variables then variables
          else current :: variables
        else if Term.is_abs current then
          let val (variable,body) = Term.dest_abs current
          in visit (variable :: bound) body variables end
        else case Lib.total Term.dest_comb current of
          SOME (function, argument) =>
            (case Lib.total boolSyntax.dest_cond current of
               SOME (_,yes,no) => visit bound no (visit bound yes variables)
             | NONE => visit bound argument (visit bound function variables))
        | NONE => variables
    in visit [] term [] end

  fun ordinary_symbol_application declared_arity function =
    let val (head,applied) = boolSyntax.strip_comb function
    in
      Term.is_var head orelse
      (Term.is_const head andalso length applied < declared_arity head)
    end

  (* The function came from a typed application, so finding its residual
     type in the producer's type also identifies the argument position. *)
  fun collection_parameter_index function variable =
    let
      val residual_type = Term.type_of function
      fun find index ty =
        if Type.compare (ty,residual_type) = EQUAL then SOME index
        else
          case Lib.total Type.dom_rng ty of
            SOME (_,range) => find (index + 1) range
          | NONE => NONE
    in find 0 (Term.type_of variable) end

  fun computed_pairs declared_arity is_marked term =
    case Lib.total Term.dest_comb term of
      SOME (function,argument) =>
        if is_marked argument andalso
           not (ordinary_symbol_application declared_arity function) then
          List.mapPartial (fn variable =>
            Option.map (fn index => (variable,index,argument))
              (collection_parameter_index function variable))
            (producer_variables function)
        else []
    | NONE => []

  fun computed_applications declared_arity is_marked subterms =
    List.concat (List.map (computed_pairs declared_arity is_marked) subterms)

  fun has_bound_application declared_arity
      {check_marked_results} is_marked roots =
    let
      fun strict_result_type result ty =
        case Lib.total Type.dom_rng ty of
          SOME (_, range) => Type.compare (range, result) = EQUAL orelse
            strict_result_type result range
        | NONE => false
      fun computed_bound_result bound term =
        case Lib.total Term.dest_comb term of
          SOME (function, _) =>
            not (ordinary_symbol_application declared_arity function) andalso
            List.exists (fn variable =>
              member variable bound andalso
              strict_result_type (Term.type_of term)
                (Term.type_of variable))
              (producer_variables function)
        | NONE => false
      fun marked_application_prefix marked term =
        case Lib.total Term.dest_comb term of
          SOME (function, _) =>
            marked term orelse marked_application_prefix marked function
        | NONE => false
      fun visit bound term =
        if Term.is_abs term then
          let val (variable,body) = Term.dest_abs term
          in visit (variable :: bound) body end
        else
          let
            val (function,arguments) = boolSyntax.strip_comb term
            val applies_bound = member function bound
            fun computed_applies_bound prefix =
              List.exists (fn (variable,_,_) =>
                member variable bound)
                (computed_pairs declared_arity is_marked prefix)
          in
            (applies_bound andalso List.exists is_marked arguments) orelse
            marked_application_prefix computed_applies_bound term orelse
            (check_marked_results andalso
             (if applies_bound then marked_application_prefix is_marked term
              else marked_application_prefix
                (fn prefix => is_marked prefix andalso
                  computed_bound_result bound prefix) term))
            orelse
            (check_marked_results andalso
             Term.is_abs function andalso
             visit bound function) orelse
            List.exists (visit bound) arguments
          end
    in List.exists (visit []) roots end

  type signature_witnesses =
    {arguments : (int, Term.term) Redblackmap.dict,
     results : (int, Term.term) Redblackmap.dict,
     last_argument : int, last_result : int}
  type contextual_signatures =
    (Term.term, signature_witnesses) Redblackmap.dict

  val empty_contextual_signatures : contextual_signatures =
    Redblackmap.mkDict Term.compare
  val empty_witnesses : signature_witnesses =
    {arguments = Redblackmap.mkDict Int.compare,
     results = Redblackmap.mkDict Int.compare,
     last_argument = ~1, last_result = 0}

  fun contextual_argument (signatures : contextual_signatures)
      head index =
    case Redblackmap.peek (signatures, head) of
      SOME {arguments, ...} =>
        Redblackmap.peek (arguments, index)
    | NONE => NONE

  fun contextual_result (signatures : contextual_signatures)
      head index =
    case Redblackmap.peek (signatures, head) of
      SOME {results, ...} => Redblackmap.peek (results, index)
    | NONE => NONE

  fun contextual_limits (signatures : contextual_signatures) head =
    Option.map (fn {last_argument, last_result, ...} =>
      (last_argument, last_result)) (Redblackmap.peek (signatures, head))

  fun contextual_signatures
      {is_head, is_collection, abstraction_children, skip_term} roots =
    let
      val signatures = ref empty_contextual_signatures
      fun collect term head args =
        let
          val old = Option.getOpt
            (Redblackmap.peek (!signatures, head), empty_witnesses)
          fun record 0 _ witnesses = witnesses
            | record rank prefix
                {arguments, results, last_argument, last_result} =
                let
                  val (function, arg) = Term.dest_comb prefix
                  val index = rank - 1
                  val (arguments, last_argument) =
                    if is_collection arg then
                      (Redblackmap.insert (arguments,index,arg),
                       Int.max (index,last_argument))
                    else (arguments,last_argument)
                  val (results, last_result) =
                    if is_collection prefix then
                      (Redblackmap.insert (results,rank,prefix),
                       Int.max (rank,last_result))
                    else (results,last_result)
                in record index function
                  {arguments=arguments, results=results,
                   last_argument=last_argument, last_result=last_result}
                end
          val witnesses = record (length args) term old
        in
          if #last_argument witnesses >= 0 orelse #last_result witnesses > 0
          then signatures := Redblackmap.insert
            (!signatures, head, witnesses)
          else ()
        end
      fun visit bound term =
        if skip_term term then ()
        else if Term.is_abs term then
          (case abstraction_children term of
             SOME children => List.app (visit bound) children
           | NONE =>
               let val (var, body) = Term.dest_abs term
               in visit (var :: bound) body end)
        else
          let val (head, args) = boolSyntax.strip_comb term in
            if is_head head andalso not (member head bound) andalso
               not (null args) then collect term head args else ();
            if Term.is_abs head then visit bound head else ();
            List.app (visit bound) args
          end
    in
      List.app (visit []) roots;
      !signatures
    end
end
