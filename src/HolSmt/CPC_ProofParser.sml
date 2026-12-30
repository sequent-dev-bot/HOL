(* Parsing cvc5's native CPC proof scripts. *)

structure CPC_ProofParser =
struct

local
  open CPC_Proof smtfloatReplayWordTheory

  val ERR = Feedback.mk_HOL_ERR "CPC_ProofParser"

  type dicts = SmtLib_Parser.dicts

  val term_intern_bucket_count = 4093
  datatype intern_order =
      Empty
    | Latest of Term.term
    | HasShallowEntries of Term.term list * Term.term list
  fun new_term_intern () =
    {table = Array.array (term_intern_bucket_count, [] : Term.term list),
     order = ref Empty}
  val cpc_term_intern = ThreadCell.new new_term_intern
  val cpc_shell_parents =
    ThreadCell.new (fn () => ([] : Term.term list Array.array list))

  fun reset_term_intern () = cpc_term_intern () := new_term_intern ()

  fun with_cpc_intern_state action input =
    let
      val cell = cpc_term_intern ()
      val parent as {table, order} = !cell
      val parent_order = !order
      val parents = !(cpc_shell_parents ())
      fun restore () =
        (order := parent_order;
         cell := parent;
         cpc_shell_parents () := parents)
      fun run () = action (table, parents) input
    in Portable.finally restore run () end

  (* Replay alternatives can share the caller's parsed shells without
     publishing their own temporary terms into that longer-lived table. *)
  fun with_cpc_shell_scope action =
    with_cpc_intern_state (fn (parent, parents) => fn input =>
      (reset_term_intern ();
       cpc_shell_parents () := parent :: parents;
       action input))

  fun term_intern_hash term =
    let
      (* Mix in machine words and reduce only at the bucket boundary.
         Use names for constants too: declarations from saved theories
         can share an epoch. Collisions still need an exact comparison. *)
      fun name_hash name =
        CharVector.foldl
          (fn (c,h) => h * 0w33 + Word.fromInt (Char.ord c))
          0w5381 name
      fun head_hash tm =
        if Term.is_var tm then name_hash (#1 (Term.dest_var tm))
        else if Term.is_const tm then
          name_hash (#Name (Term.dest_thy_const tm))
        else if Term.is_comb tm then 0w17
        else if Term.is_abs tm then 0w19
        else 0w23
      fun bounded 0 tm = head_hash tm
        | bounded depth tm =
            if Term.is_comb tm then
              let val (operator, operand) = Term.dest_comb tm in
                bounded (depth - 1) operator * 0w37 +
                bounded (depth - 1) operand * 0w17 + 0w3
              end
            (* A bucket hash is not an abstraction observation. Opening
               here can traverse/rebuild a shared body on stock kernels. *)
            else head_hash tm
    in
      Word.toInt
        (Word.mod (bounded 6 term, Word.fromInt term_intern_bucket_count))
    end

  (* Applications are interned bottom-up by their canonical children.
     Abstractions remain opaque: CPC alpha_equiv mappings name their
     source binders, so alpha-equivalent abstractions are not
     interchangeable parser occurrences.  Do not open them merely to
     recover sharing, or collect them in one quadratic-search bucket. *)
  fun same_intern_candidate candidate saved =
    Portable.pointer_eq (saved, candidate) orelse
    if Term.is_comb saved andalso Term.is_comb candidate then
      let
        val (saved_operator, saved_operand) = Term.dest_comb saved
        val (operator, operand) = Term.dest_comb candidate
      in
        Portable.pointer_eq (saved_operator, operator) andalso
        Portable.pointer_eq (saved_operand, operand)
      end
    else if Term.is_var saved andalso Term.is_var candidate then
      let
        val (saved_name, saved_type) = Term.dest_var saved
        val (name, ty) = Term.dest_var candidate
      in
        saved_name = name andalso Type.compare (saved_type, ty) = EQUAL
      end
    else if Term.is_const saved andalso Term.is_const candidate then
      Term.same_const saved candidate andalso
      Type.compare (Term.type_of saved, Term.type_of candidate) = EQUAL
    else false

  val empty_rebuilt_terms =
    Redblackmap.mkDict Int.compare :
      (int, (Term.term * Term.term) list) Redblackmap.dict

  fun intern_cpc_term term =
    if Term.is_abs term then term
    else let
      val {table, order} = !(cpc_term_intern ())
      fun lookup bucket candidate = List.find (same_intern_candidate candidate)
        (Array.sub (table, bucket))
      fun insert bucket candidate =
        let
          val entries = Array.sub (table, bucket)
          val _ =
            case !order of
              HasShallowEntries _ => ()
            (* Publish order first. An interrupted insert can leave an
               unpublished tag, which also has no parent in this table. *)
            | _ => order := Latest candidate
        in
          Array.update (table, bucket, candidate :: entries);
          candidate
        end
      (* Bottom-up insertion puts each parent after its children. A new
         application over the most recently inserted child cannot already be
         in this table. Shell-only inserts can violate that order. *)
      fun uses_latest (operator, operand) =
        case !order of
          Latest child => Portable.pointer_eq (operator, child) orelse
            Portable.pointer_eq (operand, child)
        | _ => false
      fun lookup_pointer bucket candidate =
        List.find (fn saved => Portable.pointer_eq (saved, candidate))
          (Array.sub (table, bucket))
      (* A raw shared child can be rebuilt to a different representative.
         Keep those results until the current traversal finishes. *)
      val rebuilt_terms = ref empty_rebuilt_terms
      fun lookup_rebuilt bucket candidate =
        case Redblackmap.peek (!rebuilt_terms, bucket) of
          NONE => NONE
        | SOME entries =>
            Option.map #2 (List.find (fn (source, _) =>
              Portable.pointer_eq (source, candidate)) entries)
      fun remember bucket candidate result =
        rebuilt_terms := Redblackmap.update (!rebuilt_terms, bucket,
          fn entries => (candidate, result) :: Option.getOpt (entries, []))
      (* Check only one possible representative and follow at most one
         unresolved child per shell. A clean table guarantees that the
         saved shell uses its canonical children all the way down. *)
      fun match_recent bucket candidate =
        case !order of
          Latest _ =>
            let
              fun same_child left right =
                Portable.pointer_eq (left, right) orelse
                ((Term.is_var left orelse Term.is_const left) andalso
                 same_intern_candidate right left)
              (* Consume the bucket spine only as far as the match descends. *)
              fun follow entries spare (source, saved) =
                same_child source saved orelse
                (case entries of
                   _ :: rest => descend rest spare (source, saved)
                 | [] => spare > 0 andalso
                     descend [] (spare - 1) (source, saved))
              and descend entries spare (source, saved) =
                Term.is_comb source andalso Term.is_comb saved andalso
                let
                  val (fl, xl) = Term.dest_comb source
                  val (fr, xr) = Term.dest_comb saved
                in
                  if same_child fl fr then follow entries spare (xl, xr)
                  else same_child xl xr andalso follow entries spare (fl, fr)
                end
              val entries = Array.sub (table, bucket)
            in
              case entries of
                saved :: _ =>
                  if follow entries 8 (candidate, saved) then
                    SOME saved else NONE
              | [] => NONE
            end
        | _ => NONE
      fun intern outer candidate =
        let val bucket = term_intern_hash candidate in
          if Term.is_comb candidate then
            let
              val children as (operator, operand) = Term.dest_comb candidate
              val existing =
                case lookup_rebuilt bucket candidate of
                  SOME saved => SOME saved
                | NONE =>
                    if uses_latest children then NONE
                    else
                      case lookup_pointer bucket candidate of
                        NONE => if outer then match_recent bucket candidate
                                else NONE
                      | some => some
            in
              case existing of
                SOME saved => saved
              | NONE =>
                let
                  val operator' = intern_child operator
                  val operand' = intern_child operand
                  val rebuilt =
                    if Portable.pointer_eq (operator, operator') andalso
                       Portable.pointer_eq (operand, operand') then candidate
                    else Term.mk_comb (operator', operand')
                  (* Interning only changes sharing. All leaves and
                     application nodes sampled by the hash are unchanged. *)
                  val result =
                    if uses_latest (operator', operand') then
                      insert bucket rebuilt
                    else
                      case lookup bucket rebuilt of
                        SOME saved => saved
                      | NONE => insert bucket rebuilt
                  val _ = if outer orelse
                    Portable.pointer_eq (candidate, result) then ()
                    else remember bucket candidate result
                in
                  result
                end
            end
          else
            case lookup bucket candidate of
              SOME saved => saved
            | NONE => insert bucket candidate
        end
      and intern_child candidate =
        if Term.is_abs candidate then candidate else intern false candidate
    in intern true term end

  (* Intern only this shell, never canonicalizing or rebuilding children.
     The caller must admit leaf types before lookup: exact type comparison
     below is not itself resource-bounded.  The existing bounded bucket hash
     is shared with intern_cpc_term; abstractions remain entirely opaque. *)
  fun intern_cpc_shell candidate =
    if Term.is_abs candidate then candidate
    else
      let
        val {table, order} = !(cpc_term_intern ())
        val same_candidate = same_intern_candidate candidate
        val bucket = term_intern_hash candidate
        val entries = Array.sub (table, bucket)
        (* Consecutive inserted shells can each contain the preceding shell.
           No member of this chain can itself contain the latest shell.
           Keep searching older entries, which may predate their children. *)
        val older =
          case (!order, entries) of
            (HasShallowEntries (installed, tail), latest :: _) =>
              if Portable.pointer_eq (installed, entries) andalso
                 Term.is_comb candidate then
                let val (operator, operand) = Term.dest_comb candidate
                in
                  if Portable.pointer_eq (latest, operator) orelse
                     Portable.pointer_eq (latest, operand) then tail
                  else entries
                end
              else entries
          | _ => entries
        fun parent [] = NONE
          | parent (table :: rest) =
              (case List.find same_candidate (Array.sub (table,bucket)) of
                 SOME saved => SOME saved
               | NONE => parent rest)
      in
        case List.find same_candidate older of
          SOME saved => saved
        | NONE =>
            (case parent (!(cpc_shell_parents ())) of
               SOME saved => saved
             | NONE =>
                 let val updated = candidate :: entries in
                   (* Mark the table shallow before publishing the entry. *)
                   order := HasShallowEntries (updated, older);
                   Array.update (table, bucket, updated);
                   candidate
                 end)
      end

  fun intern_located ({term, provenance} : located_term) =
    {term = intern_cpc_term term, provenance = provenance}

  (* Mutable elaboration information belongs to one proof. A table starts
     empty, while an input can be supplied by the caller. Replay restores the
     proof's state so delayed terms share the same variable allocations. *)
  local
    val savers = ref ([] : (unit -> unit -> unit) list)
    val clearers = ref ([] : (unit -> unit) list)
  in
    fun parse_input initial =
      let
        val cell = ThreadCell.new initial
        fun save () =
          let val value = !(cell ()) in fn () => cell () := value end
      in savers := save :: !savers; cell end
    fun parse_table empty =
      let val cell = parse_input empty
      in clearers := (fn () => cell () := empty ()) :: !clearers; cell end
    fun clear_parse_tables () = List.app (fn clear => clear ()) (!clearers)
    (* Returns the action that sets the state back to what it is now. *)
    fun save_parse_state () =
      let val restores = List.map (fn save => save ()) (!savers)
      in fn () => List.app (fn restore => restore ()) restores end
  end

  (* Runs [action] with the parser state [context].  What the action adds to
     the state stays in [context]. *)
  fun with_parse_context context action input =
    let
      fun install () =
        let val restore = save_parse_state ()
        in (!context) (); restore end
      fun save_and_restore restore =
        (context := save_parse_state (); restore ())
    in
      Portable.bracket install save_and_restore (fn _ => action input)
    end

  datatype raw_term = datatype CPC_RareInstance.raw_term

  val read_raw_term = CPC_RareInstance.read_raw_term

  val cpc_bound_variables = parse_table (fn () => ([] : Term.term list))

  fun with_cpc_binders variables =
    let val current = cpc_bound_variables ()
    in Portable.with_flag (current, variables @ !current) end

  type empty_vectors = (string, unit -> bool) Redblackmap.dict

  datatype definition_value =
      TermAlias of {located: located_term Susp.susp,
                    empty: (unit -> bool) option}
    | ListAlias of located_term list Susp.susp
    | ListMetadata

  datatype definition = Definition of
    {raw: raw_term, value: definition_value, context: term_context}
  withtype term_context =
    {dicts: dicts, definitions: (string, definition) Redblackmap.dict,
     empty_vectors: empty_vectors, bound: Term.term list}

  val cpc_definitions = parse_table (fn () =>
    (Redblackmap.mkDict String.compare :
      (string, definition) Redblackmap.dict))
  val cpc_empty_vectors = parse_table (fn () =>
    (Redblackmap.mkDict String.compare : empty_vectors))

  fun term_context (dicts_ref : dicts ref) : term_context =
    {dicts = !dicts_ref, definitions = !(cpc_definitions ()),
     empty_vectors = !(cpc_empty_vectors ()),
     bound = !(cpc_bound_variables ())}

  fun suspend_term {dicts, definitions, empty_vectors, bound} elaborate =
    let
      fun build () =
        let
          val defs = cpc_definitions ()
          val empties = cpc_empty_vectors ()
          val saved_defs = !defs
          val saved_empties = !empties
          fun run () =
            (defs := definitions;
             empties := empty_vectors;
             Portable.with_flag (cpc_bound_variables (), bound)
               elaborate (ref dicts))
        in
          Portable.finally
            (fn () => (defs := saved_defs; empties := saved_empties)) run ()
        end
    in
      Susp.delay build
    end

  fun record_definition key definition =
    cpc_definitions () := Redblackmap.insert
      (!(cpc_definitions ()), key, definition)

  (* Keep the parser's open body. Reopening its closed image with the
     kernel's abstraction destructor would copy shared operands. *)
  datatype binder_kind = Forall | Exists | Lambda

  type open_block =
    {kind : binder_kind, variables : Term.term list, body : Term.term}

  fun bind Forall = boolSyntax.list_mk_forall
    | bind Exists = boolSyntax.list_mk_exists
    | bind Lambda = Term.list_mk_abs

  fun binder_kind tm =
    if Term.is_abs tm then SOME Lambda
    else if boolSyntax.is_forall tm then SOME Forall
    else if boolSyntax.is_exists tm then SOME Exists
    else NONE

  fun is_binder tm = Option.isSome (binder_kind tm)

  fun binder_abstraction Lambda tm = tm
    | binder_abstraction _ tm = Term.rand tm

  fun cpc_term_table () = SmtPointerTable.new
    {hint = SmtReplayImport.pointer_code 4, initial = 7, plateau = 4093}

  type closure =
    {parameters : Term.term list, body : Term.term,
     definitions : (Term.term * Term.term) list,
     heads : (Term.term, Term.term) Lib.subst, source_beta : bool}

  val cpc_closed_functions = parse_table (fn () =>
    cpc_term_table () : closure SmtPointerTable.table)

  fun closed_function term = Option.isSome
    (SmtPointerTable.lookup (!(cpc_closed_functions ())) term)

  (* Interning can rebuild a quantifier application over the same predicate.
     Its nominal kind and that predicate identify the view together. *)
  val cpc_open_binders = parse_table (fn () =>
    cpc_term_table () : open_block list SmtPointerTable.table)

  fun open_binder tm =
    case binder_kind tm of
      NONE => NONE
    | SOME kind =>
        let
          val blocks = SmtPointerTable.lookup (!(cpc_open_binders ()))
            (binder_abstraction kind tm)
        in Option.mapPartial
          (List.find (fn block => #kind block = kind)) blocks end

  fun remember_binder term (block : open_block) =
    let
      val kind = #kind block
      val key = binder_abstraction kind term
      val table = !(cpc_open_binders ())
      val old = Option.getOpt (SmtPointerTable.lookup table key, [])
      val remaining = List.filter (fn view => #kind view <> kind) old
    in SmtPointerTable.insert table key (block :: remaining) end

  fun binder_view tm =
    let
      val (kind, dest) =
        if boolSyntax.is_forall tm then (Forall, boolSyntax.dest_forall)
        else if boolSyntax.is_exists tm then (Exists, boolSyntax.dest_exists)
        else (Lambda, Term.dest_abs)
    in
      case open_binder tm of
        SOME block => block
      | NONE =>
          let val (variable, body) = dest tm
          in {kind = kind, variables = [variable], body = body} end
    end

  fun binder_free_variables () =
    let
      val free = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 7, plateau = 4093}
      fun free_vars tm = SmtPointerTable.memo free tm (fn () =>
        if Term.is_abs tm andalso closed_function tm then Term.empty_varset
        else if Term.is_var tm then HOLset.add (Term.empty_varset, tm)
        else if is_binder tm then
          (case open_binder tm of
             SOME {variables, body, ...} =>
               HOLset.difference (free_vars body,
                 HOLset.fromList Term.var_compare variables)
           | NONE => Term.FVL [tm] Term.empty_varset)
        else if Term.is_comb tm then
          let val (f, x) = Term.dest_comb tm
          in HOLset.union (free_vars f, free_vars x) end
        else Term.empty_varset)
    in free_vars end

  (* A node can be shared by different lexical paths. The caller supplies
     the part of its environment that can affect the node's interpretation. *)
  fun scope_memo compare hint =
    let
      fun hash (term, environment) = Word.+
        (SmtReplayImport.pointer_code 4 term, Word.* (0w97, hint environment))
      val table = SmtPointerTable.new
        {hint = hash, initial = 7, plateau = 4093}
      fun same ((tm, env), (other, enclosing)) =
        Portable.pointer_eq (tm, other) andalso compare (env, enclosing) = EQUAL
    in fn environment => fn term =>
      SmtPointerTable.memo_with same table (term, environment) end

  fun scope_hint part =
    List.foldl (fn (value, hash) =>
      Word.+ (Word.* (0w37, hash), part value)) 0w0

  (* Project terms independent of the current binders at their first
     occurrence. A nested predicate only adds its own variables to the
     relevant environment of the whole predicate. *)
  fun binder_projection free_vars keep hide =
    let
      val seen = scope_memo (Lib.list_compare Term.var_compare)
        (scope_hint (SmtReplayImport.pointer_code 0))
      fun abstract bound tm =
        if Term.is_var tm orelse Term.is_const tm orelse keep tm then tm
        else
          let val relevant = HOLset.intersection (bound, free_vars tm) in
            if HOLset.isEmpty relevant then hide tm
            else seen (HOLset.listItems relevant) tm (fn () =>
              if is_binder tm then
                (case open_binder tm of
                   NONE => tm
                 | SOME {kind, variables, body} =>
                     let
                       val opened = abstract
                         (HOLset.addList (relevant, variables)) body
                       val view = bind kind (variables, opened)
                       val _ = remember_binder view
                         {kind = kind, variables = variables, body = opened}
                     in view end)
              else
                let val (f, x) = Term.dest_comb tm
                in Term.mk_comb (abstract relevant f, abstract relevant x) end)
          end
    in fn variables =>
      List.map (abstract (HOLset.fromList Term.var_compare variables)) end

  (* Restore independent pieces once, after constructing the binder or
     checking a theorem about its compact form. *)
  fun project_binder_parts keep variables roots =
    let
      val substitutions = ref []
      val outside = cpc_term_table ()
      fun hide tm = SmtPointerTable.memo outside tm (fn () =>
        let val variable = Term.genvar (Term.type_of tm) in
          substitutions := {redex = variable, residue = tm} :: !substitutions;
          variable
        end)
      val compact = binder_projection (binder_free_variables ()) keep hide
        variables roots
    in (compact, !substitutions) end

  fun abstract_binder_parts variables roots =
    project_binder_parts (Lib.K false) variables roots

  fun reclose ({kind, variables, body} : open_block) =
    if List.null variables then body
    else
      let
        val (parts, restore) = abstract_binder_parts variables [body]
        val term = Term.subst restore (bind kind (variables, List.hd parts))
        val _ = remember_binder term
          {kind = kind, variables = variables, body = body}
      in term end

  (* Work on lexical bodies, freshening a binder both in its recorded
     view and in its native image when it would capture an incoming value. *)
  fun substitute_cpc_syntax expand close apply surrounding substitutions root =
    let
      val free_vars = binder_free_variables ()
      fun substitute surrounding substitutions =
        let
          val seen = cpc_term_table ()
          val images = List.foldl (fn ({redex, residue}, map) =>
            Redblackmap.insert (map, redex, residue))
            (Redblackmap.mkDict Term.var_compare) substitutions
          val domains = HOLset.fromList Term.var_compare
            (List.map #redex substitutions)
          fun walk tm = SmtPointerTable.memo seen tm (fn () =>
            if HOLset.isEmpty (HOLset.intersection (domains, free_vars tm))
            then tm
            else
              case expand tm of
                SOME opened => walk opened
              | NONE =>
                  if is_binder tm then
                    let
                      val {kind, variables, body} = binder_view tm
                      val bound = HOLset.fromList Term.var_compare variables
                      val inner = List.filter (fn {redex, ...} =>
                        not (HOLset.member (bound, redex))) substitutions
                      val incoming = List.foldl (fn ({residue, ...}, vars) =>
                        HOLset.union (vars, free_vars residue))
                        Term.empty_varset inner
                      val fresh = List.map (fn variable =>
                        if HOLset.member (incoming, variable)
                        then Term.genvar (Term.type_of variable)
                        else variable) variables
                      val renames = ListPair.mapEq (fn (redex, residue) =>
                        {redex = redex, residue = residue}) (variables, fresh)
                      val opened = substitute (fresh @ surrounding)
                        (inner @ renames) body
                    in close surrounding
                      {kind = kind, variables = fresh, body = opened} end
                  else if Term.is_comb tm then
                    let
                      val (f, x) = Term.dest_comb tm
                      val f' = walk f
                      val x' = walk x
                    in
                      case apply domains (f, f', x') of
                        SOME result => result
                      | NONE =>
                          if Portable.pointer_eq (f, f') andalso
                             Portable.pointer_eq (x, x') then tm
                          else intern_cpc_term (Term.mk_comb (f', x'))
                    end
                  else if Term.is_var tm then
                    Option.getOpt (Redblackmap.peek (images, tm), tm)
                  else tm)
        in walk end
    in substitute surrounding substitutions root end

  fun substitute_view substitutions =
    substitute_cpc_syntax (Lib.K NONE) (Lib.K reclose)
      (Lib.K (Lib.K NONE)) [] substitutions

  val cpc_compact_functions = parse_table (fn () =>
    SmtPointerTable.new {hint = SmtReplayImport.pointer_code 4,
      initial = 1, plateau = 4093} :
      Term.term SmtPointerTable.table)

  val cpc_closures = parse_table (fn () =>
    Redblackmap.mkDict Int.compare :
      (int, (Term.term * closure) list) Redblackmap.dict)

  fun has_cpc_closures () = Redblackmap.numItems (!(cpc_closures ())) > 0

  (* Collect captures in source order, even below an inner binder. Memoize
     each term's own free occurrences so scopes never share a visited set. *)
  fun ordered_captures () =
    let
      val memo = cpc_term_table ()
      fun unique variables =
        let
          fun add (variable, (seen, ordered)) =
            if HOLset.member (seen, variable) then (seen, ordered)
            else (HOLset.add (seen, variable), variable :: ordered)
        in List.rev (#2 (List.foldl add (Term.empty_varset, []) variables)) end
      fun captures tm = SmtPointerTable.memo memo tm (fn () =>
        if Term.is_abs tm andalso closed_function tm then []
        else if Term.is_var tm then [tm]
        else if is_binder tm then
          let
            val {variables, body, ...} = binder_view tm
            val locals = HOLset.fromList Term.var_compare variables
          in List.filter (fn v => not (HOLset.member (locals, v)))
               (captures body) end
        else if Term.is_comb tm then
          let val (f, x) = Term.dest_comb tm
          in unique (captures f @ captures x) end
        else [])
    in captures end

  (* Packing can hide a source beta redex inside an administrative
     application. Preserve this distinction in the owning recipe. *)
  fun has_source_beta root =
    let
      val memo = cpc_term_table ()
      fun visit tm = SmtPointerTable.memo memo tm (fn () =>
        if Term.is_comb tm andalso not (is_binder tm) then
          let val (f, x) = Term.dest_comb tm in
            if Term.is_abs f then
              case SmtPointerTable.lookup (!(cpc_closed_functions ())) f of
                SOME {source_beta, ...} => source_beta orelse visit x
              | NONE => true
            else visit f orelse visit x
          end
        else if is_binder tm then
          case open_binder tm of
            SOME {body, ...} => visit body
          | NONE => false
        else false)
    in visit root end

  datatype alpha_node = AlphaNode of int * alpha_key * bool
  and alpha_key =
      AlphaAtom of Term.term
    | AlphaBound of int * Type.hol_type
    | AlphaApplication of alpha_node * alpha_node
    | AlphaBinder of binder_kind * Type.hol_type * alpha_node

  fun alpha_number (AlphaNode (number, _, _)) = number
  fun alpha_shape (AlphaNode (_, shape, _)) = shape
  fun alpha_has_free (AlphaNode (_, _, has_free)) = has_free

  fun alpha_compare (x, y) = Int.compare (alpha_number x, alpha_number y)

  fun shape_has_free (AlphaAtom tm) = Term.is_var tm
    | shape_has_free (AlphaBound _) = false
    | shape_has_free (AlphaApplication (f, x)) =
        alpha_has_free f orelse alpha_has_free x
    | shape_has_free (AlphaBinder (_, _, body)) = alpha_has_free body

  fun alpha_tag (AlphaAtom _) = 0
    | alpha_tag (AlphaBound _) = 1
    | alpha_tag (AlphaApplication _) = 2
    | alpha_tag (AlphaBinder _) = 3

  fun binder_tag Forall = 0
    | binder_tag Exists = 1
    | binder_tag Lambda = 2

  fun compare_alpha_keys (AlphaAtom x, AlphaAtom y) = Term.compare (x, y)
    | compare_alpha_keys (AlphaBound x, AlphaBound y) =
        Lib.pair_compare (Int.compare, Type.compare) (x, y)
    | compare_alpha_keys (AlphaApplication x, AlphaApplication y) =
        Lib.pair_compare (alpha_compare, alpha_compare) (x, y)
    | compare_alpha_keys (AlphaBinder (k, ty, x), AlphaBinder (j, ty', y)) =
        Lib.pair_compare (Int.compare, Lib.pair_compare
          (Type.compare, alpha_compare)) ((binder_tag k, (ty, x)),
            (binder_tag j, (ty', y)))
    | compare_alpha_keys (x, y) = Int.compare (alpha_tag x, alpha_tag y)

  type alpha_scope = int * (Term.term, int) Redblackmap.dict

  val empty_alpha_scope : alpha_scope =
    (0, Redblackmap.mkDict Term.var_compare)

  fun extend_alpha_scope variables scope =
    let
      fun enter (variable, (depth, environment)) =
        (depth + 1, Redblackmap.insert (environment, variable, depth))
    in List.foldl enter scope variables end

  (* Give bound occurrences lexical positions. Free atoms keep their exact
     kernel identity. The quotient is local to this packing pass, and the
     representatives are independent of the recorded nominal views. *)
  type alpha_identities =
    {term : Term.term -> int, recipe : closure -> int,
     scope : alpha_scope -> Term.term -> alpha_node}

  fun alpha_identities free_vars : alpha_identities =
    let
      val keys = ref (Redblackmap.mkDict compare_alpha_keys)
      val functions = cpc_term_table ()
      val recipes = !(cpc_closed_functions ())
      val empty = Redblackmap.mkDict Term.var_compare
      fun node key =
        case Redblackmap.peek (!keys, key) of
          SOME existing => existing
        | NONE =>
            let
              val result = AlphaNode
                (Redblackmap.numItems (!keys), key, shape_has_free key)
            in keys := Redblackmap.insert (!keys, key, result); result end
      fun variable_hint (variable, position) = Word.+
        (Word.* (0w31, SmtReplayImport.pointer_code 0 variable),
         Word.fromInt position)
      fun scan heads =
        let
          val roots = cpc_term_table ()
          val contextual = scope_memo (Lib.list_compare (Lib.pair_compare
            (Term.var_compare, Int.compare))) (scope_hint variable_hint)
          fun leaf level binders tm =
            if Term.is_var tm then
              (case Redblackmap.peek (binders, tm) of
                 SOME position =>
                   node (AlphaBound
                     (level - position - 1, Term.type_of tm))
               | NONE =>
                   (case Redblackmap.peek (heads, tm) of
                      SOME key => key | NONE => node (AlphaAtom tm)))
            else
              case SmtPointerTable.lookup recipes tm of
                SOME recipe => owned tm recipe
              | NONE =>
                  if is_binder tm then
                    let val {kind, variables, body} = binder_view tm
                    in abstract level binders kind variables body end
                  else if Term.is_comb tm then
                    let
                      val (f, x) = Term.dest_comb tm
                      val visit = identify level binders
                    in node (AlphaApplication (visit f, visit x)) end
                  else node (AlphaAtom tm)
          and abstract level binders kind variables body =
            let
              val (depth, environment) =
                extend_alpha_scope variables (level, binders)
              val body_id = identify depth environment body
              fun wrap (variable, value) =
                node (AlphaBinder (kind, Term.type_of variable, value))
            in List.foldr wrap body_id variables end
          and identify level binders tm =
            if level = 0 then standalone tm
            else
              let
                fun position variable = Option.map
                  (fn depth => (variable, level - depth - 1))
                  (Redblackmap.peek (binders, variable))
                val relevant = List.mapPartial position
                  (HOLset.listItems (free_vars tm))
              in
                if List.null relevant then standalone tm
                else contextual relevant tm (fn () => leaf level binders tm)
              end
          and standalone tm = SmtPointerTable.memo roots tm
            (fn () => leaf 0 empty tm)
        in (standalone, abstract 0 empty Lambda,
             fn (level, binders) => identify level binders) end
      (* The recipe keeps earlier code as free placeholders. Classify that
         small syntax with the head keys installed in its lexical table. *)
      and owned tm recipe = SmtPointerTable.memo functions tm
        (fn () => recipe_identity recipe)
      and recipe_identity ({parameters, body, heads, ...} : closure) =
        let
          fun restore ({redex, residue}, map) =
            Redblackmap.insert (map, redex,
              owned residue (valOf (SmtPointerTable.lookup recipes residue)))
          val head_keys =
            List.foldl restore (Redblackmap.mkDict Term.var_compare) heads
          val (_, abstract, _) = scan head_keys
        in abstract parameters body end
      val (identify, _, contextual) = scan (Redblackmap.mkDict Term.var_compare)
    in {term = alpha_number o identify, recipe = alpha_number o recipe_identity,
        scope = contextual} end

  val cpc_proof_alpha = parse_table (fn () =>
    Susp.delay (fn () => alpha_identities (binder_free_variables ())))

  fun proof_alpha () = Susp.force (!(cpc_proof_alpha ()))

  (* An alpha-equivalent formula can have several source block sizes.
     Record them from largest to smallest. *)
  val cpc_forall_blocks = parse_table (fn () =>
    (Redblackmap.mkDict Int.compare : (int, int list) Redblackmap.dict))

  fun forall_block_key term = #term (proof_alpha ()) term

  fun cpc_forall_block_size term = Option.getOpt
    (Redblackmap.peek (!(cpc_forall_blocks ()), forall_block_key term), [])

  fun record_forall_block (term, size) =
    let
      val blocks = cpc_forall_blocks ()
      val key = forall_block_key term
      val sizes = Option.getOpt (Redblackmap.peek (!blocks, key), [])
    in
      if List.exists (fn seen => seen = size) sizes then ()
      else blocks := Redblackmap.insert (!blocks, key,
        Portable.sort (fn a => fn b => a > b) (size :: sizes))
    end

  fun cpc_forall_depth term =
    let
      fun count depth tm =
        if boolSyntax.is_forall tm then
          let val {variables, body, ...} = binder_view tm
          in count (depth + List.length variables) body end
        else depth
    in count 0 term end

  fun cpc_skolem_block_sizes (SOME size) _ = [size]
    | cpc_skolem_block_sizes NONE quantified =
        case cpc_forall_block_size quantified of
          [] => [cpc_forall_depth quantified]
        | sizes => sizes

  fun same_cpc_term left right =
    Portable.pointer_eq (left, right) orelse
    let val identify = #term (proof_alpha ())
    in identify left = identify right end

  fun record_cpc_binder_block (name, size, term) =
    if name = "forall" then record_forall_block (term, size) else ()

  (* A function of the free variables represents a dependent DAG. Its
     lets bind application results by position in the original DAG. *)
  fun compact_cpc_function free_vars identify source =
    let
      val functions = !(cpc_compact_functions ())
      fun compile () =
        let
          val nodes = ref (Redblackmap.mkDict Int.compare)
          val holes = ref []
          val heads = ref []
          val definitions = ref []
          val captures = ordered_captures ()
          val data_slots = ref (Redblackmap.mkDict Int.compare)
          val head_slots = ref (Redblackmap.mkDict Int.compare)
          fun hide tm =
            let
              val key = identify tm
              val (slots, substitutions) =
                if Term.is_abs tm andalso closed_function tm
                then (head_slots, heads) else (data_slots, holes)
            in
              case Redblackmap.peek (!slots, key) of
                SOME name => name
              | NONE =>
                  let val name = Term.genvar (Term.type_of tm) in
                    slots := Redblackmap.insert (!slots, key, name);
                    substitutions :=
                      {redex = name, residue = tm} :: !substitutions;
                    name
                  end
            end
          val scope = captures source
          val project_predicate = binder_projection free_vars (Lib.K false) hide
          fun predicate tm =
            let
              val {kind, variables, body} = binder_view tm
              val projected = List.hd
                (project_predicate (variables @ scope) [body])
            in reclose
              {kind = kind, variables = variables, body = projected} end
          fun project tm =
            if Term.is_var tm orelse Term.is_const tm then tm
            else if HOLset.isEmpty (free_vars tm) then hide tm
            else
              let val key = identify tm in
                case Redblackmap.peek (!nodes, key) of
                  SOME name => name
                | NONE =>
                    let
                      val name = Term.genvar (Term.type_of tm)
                      val rhs =
                        if is_binder tm then predicate tm
                        else
                          let
                            val (f, x) = Term.dest_comb tm
                            val operator = project f
                          in Term.mk_comb (operator, project x) end
                    in
                      nodes := Redblackmap.insert (!nodes, key, name);
                      definitions := (name, rhs) :: !definitions;
                      name
                    end
              end
          val root = project source
          val body = List.foldl (fn ((variable, value), result) =>
            boolSyntax.mk_let (Term.mk_abs (variable, result), value))
            root (!definitions)
          val captures = scope
          (* Closed shared values are explicit arguments. Earlier generated
             code can remain closed within the function and avoids adding its
             higher-order type to each successive function's parameters. *)
          val parameters = captures @ List.map #redex (List.rev (!holes))
          val actual = captures @ List.map #residue (List.rev (!holes))
          val expose_heads = Term.subst (!heads)
          val source_beta = has_source_beta source
          val recipe = {parameters = parameters, body = body,
            definitions = List.rev (!definitions), heads = !heads,
            source_beta = source_beta}
          val closures = cpc_closures ()
          val key = #recipe (proof_alpha ()) recipe
          val previous = Option.getOpt (Redblackmap.peek (!closures, key), [])
          (* Reuse the native head before putting it inside later functions.
             Equality of independently compiled code can skip the shared
             heads. Source beta metadata stays with its own code occurrence. *)
          val function = case List.find (fn (_, earlier) =>
              #source_beta earlier = source_beta) previous of
            SOME (existing, _) => existing
          | NONE =>
              let
                val candidate = expose_heads (Term.list_mk_abs (parameters, body))
                val _ = SmtPointerTable.insert (!(cpc_closed_functions ()))
                  candidate recipe
                val _ = closures := Redblackmap.insert (!closures, key,
                  (candidate, recipe) :: previous)
                val _ = remember_binder candidate
                  {kind = Lambda, variables = parameters, body = expose_heads body}
              in candidate end
        in Term.list_mk_comb (function, actual) end
    in SmtPointerTable.memo functions source compile end

  (* Cost the canonical lexical graph, with one typed node per bound
     variable. A flat block has the same suffix nodes as nested binders.
     Keep the nominal blocks in the terms that we actually reconstruct. *)
  fun compact_dependent_parts free_vars (identify : alpha_identities Susp.susp)
      has_binders variables root =
    let
      val active = HOLset.fromList Term.var_compare variables
      fun captures tm =
        not (HOLset.isEmpty (HOLset.intersection (active, free_vars tm)))
      fun key scope tm = #scope (Susp.force identify) scope tm
      val dependencies = ref (Redblackmap.mkDict Int.compare)
      fun dependent node =
        if not (alpha_has_free node) then false
        else
          let val id = alpha_number node in
            case Redblackmap.peek (!dependencies, id) of
              SOME answer => answer
            | NONE =>
                let
                  val answer = case alpha_shape node of
                      AlphaAtom tm => HOLset.member (active, tm)
                    | AlphaApplication (f, x) => dependent f orelse dependent x
                    | AlphaBinder (_, _, body) => dependent body
                    | AlphaBound _ => false
                in dependencies := Redblackmap.insert
                     (!dependencies, id, answer); answer end
          end
      fun mark_new seen node =
        let val id = alpha_number node in
          if HOLset.member (!seen, id) then false
          else (seen := HOLset.add (!seen, id); true)
        end
      fun shared_binders node =
        let
          val seen = ref (HOLset.empty Int.compare)
          fun visit node =
            case alpha_shape node of
              AlphaApplication (f, x) => dependent node andalso
                (not (mark_new seen node) orelse visit f orelse visit x)
            | AlphaBinder (_, _, body) => dependent node andalso
                (not (mark_new seen node) orelse visit body)
            | _ => false
        in visit node end
      (* Without binders the original applications are already interned. *)
      fun shared_applications node =
        let
          val seen = cpc_term_table ()
          fun visit tm = Term.is_comb tm andalso captures tm andalso
            (not (SmtPointerTable.mark seen tm) orelse
             let val (f, x) = Term.dest_comb tm in visit f orelse visit x end)
        in visit node end
      fun encoded root =
        let
          val seen = ref (HOLset.empty Int.compare)
          fun size node : IntInf.int =
            case alpha_shape node of
              AlphaApplication (f, x) =>
                if dependent node andalso mark_new seen node
                then 5 + size f + size x else 1
            | AlphaBinder (_, _, body) =>
                if dependent node andalso mark_new seen node
                then 5 + size body else 1
            | _ => 1
        in size root end
      fun binder_work node body work =
        if alpha_number node = alpha_number body then work
        else case alpha_shape node of
           AlphaBinder (kind, _, inner) =>
             (if kind = Lambda then 1 else 3) + binder_work inner body work
         | _ => raise ERR "binder_work" "expected a lexical binder suffix"
      fun rebuild tm f x f' x' =
        if Portable.pointer_eq (f, f') andalso Portable.pointer_eq (x, x')
        then tm else intern_cpc_term (Term.mk_comb (f', x'))
      fun rebuild_binder tm ({kind, variables, body} : open_block) opened =
        if Portable.pointer_eq (body, opened) then tm
        else reclose {kind = kind, variables = variables, body = opened}
      val projected = scope_memo Int.compare Word.fromInt
      fun compact scope tm =
        if Term.is_var tm orelse Term.is_const tm orelse not (captures tm)
        then (tm, 1)
        else
          let val node = key scope tm in
            if not (dependent node) then (tm, 1)
            else projected (alpha_number node) tm (fn () =>
              case open_binder tm of
                SOME (block as {variables, body, ...}) =>
                  let
                    val inner = extend_alpha_scope variables scope
                    val body_key = key inner body
                    val (body', work) = compact inner body
                  in (rebuild_binder tm block body',
                       binder_work node body_key work) end
              | NONE =>
                  if Term.is_comb tm then
                    let
                      val (f, x) = Term.dest_comb tm
                      val (f', left) = compact scope f
                      val (x', right) = compact scope x
                      val exposed = rebuild tm f x f' x'
                      val work = 1 + left + right
                    in
                      if work > encoded (key scope exposed) then
                        let
                          val packed = compact_cpc_function free_vars
                            (#term (Susp.force identify)) exposed
                        in (packed, 1 + 2 * IntInf.fromInt
                              (List.length (#2 (boolSyntax.strip_comb packed))))
                        end
                      else (exposed, work)
                    end
                  else (tm, 1))
          end
    in
      (* A leading nominal binder was already prepared with its enclosing
         variables. Keep its lexical body and its operator boundary intact. *)
      if is_binder root orelse not (captures root) orelse
        not (if has_binders then shared_binders (key empty_alpha_scope root)
             else shared_applications root) then root
      else
        let
          val (head, operands) = boolSyntax.strip_comb root
          val arguments = List.map (#1 o compact empty_alpha_scope) operands
        in
          if ListPair.allEq Portable.pointer_eq (operands, arguments)
          then root else List.foldl (fn (arg, function) =>
            intern_cpc_term (Term.mk_comb (function, arg))) head arguments
        end
    end

  (* A suspended alias keeps its elaborated body. At a new occurrence,
     only enclosing variables actually free in that body affect packing. *)
  type scope_view = {kind : binder_kind, variables : Term.term list,
    enclosing : Term.term HOLset.set, source : Term.term, body : Term.term,
    term : Term.term}

  val cpc_scope_views = parse_table (fn () =>
    cpc_term_table () : scope_view list SmtPointerTable.table)

  val cpc_scope_sources = parse_table (fn () =>
    cpc_term_table () : scope_view list SmtPointerTable.table)

  fun same_variables (left, right) = ListPair.allEq
    (fn (x, y) => Term.var_compare (x, y) = EQUAL) (left, right)

  fun lexical_scopes () =
    let
      val free_vars = binder_free_variables ()
      val identify = Susp.delay (fn () => alpha_identities free_vars)
      val sources = !(cpc_scope_sources ())
      val views = !(cpc_scope_views ())
      fun entries table key = Option.getOpt
        (SmtPointerTable.lookup table key, [])
      fun ambient [] _ _ = Term.empty_varset
        | ambient surrounding variables body = HOLset.intersection
            (HOLset.difference (HOLset.fromList Term.var_compare surrounding,
              HOLset.fromList Term.var_compare variables), free_vars body)
      fun close surrounding ({kind, variables, body = source} : open_block) =
        if List.null variables then prepare surrounding source
        else
          let
            val enclosing = ambient surrounding variables source
            fun suitable (view : scope_view) = #kind view = kind andalso
              same_variables (#variables view, variables) andalso
              HOLset.equal (#enclosing view, enclosing)
          in
            case List.find (fn view => suitable view andalso
                   Portable.pointer_eq (#source view, source))
                   (entries sources source) of
              SOME view => #term view
            | NONE =>
                let
                  val body = prepare
                    (variables @ HOLset.listItems enclosing) source
                  (* A separately printed predicate has the same image
                     after its lexical applications have been interned. *)
                  val previous = List.find (fn view => suitable view andalso
                    Portable.pointer_eq (#body view, body)) (entries sources body)
                  val term = case previous of
                      SOME view => #term view
                    | NONE => reclose
                        {kind = kind, variables = variables, body = body}
                  val view = {kind = kind, variables = variables, body = body,
                    source = source, enclosing = enclosing, term = term}
                  fun index key = SmtPointerTable.insert sources key
                    (view :: entries sources key)
                  val _ = index source
                  val _ = if Portable.pointer_eq (source, body) orelse
                    Option.isSome previous then () else index body
                in
                  if Option.isSome previous then ()
                  else
                    let val key = binder_abstraction kind term
                    in SmtPointerTable.insert views key
                         (view :: entries views key) end;
                  term
                end
          end
      and prepare surrounding root =
        let
          val seen = cpc_term_table ()
          val has_binders = ref false
          val bound = HOLset.fromList Term.var_compare surrounding
          fun nominal term kind =
            let
              val key = binder_abstraction kind term
            in
              case List.find (fn view => #kind view = kind)
                     (entries views key) of
                SOME {enclosing, source, variables, ...} =>
                  if HOLset.equal (enclosing,
                       ambient surrounding variables source) then term
                  else close surrounding
                    {kind = kind, variables = variables, body = source}
              | NONE =>
                  (case open_binder term of
                     SOME block => close surrounding block
                   | NONE =>
                       if HOLset.isEmpty bound orelse HOLset.isEmpty
                         (HOLset.intersection (bound, free_vars term)) then term
                       else
                         let
                           val block = binder_view term
                           val _ = remember_binder term block
                         in close surrounding block end)
            end
          fun share term = SmtPointerTable.memo seen term (fn () =>
            case binder_kind term of
              SOME kind =>
                (has_binders := true;
                 if Term.is_abs term andalso closed_function term then term
                 else nominal term kind)
            | NONE =>
                if Term.is_comb term then
                  let
                    val (f, x) = Term.dest_comb term
                    val f' = share f
                    val x' = share x
                  in
                    intern_cpc_term
                      (if Portable.pointer_eq (f, f') andalso
                          Portable.pointer_eq (x, x') then term
                       else Term.mk_comb (f', x'))
                  end
                else intern_cpc_term term)
          val body = share root
        in compact_dependent_parts free_vars identify (!has_binders)
             surrounding body end
    in (close, prepare) end

  fun close_scope surrounding block = #1 (lexical_scopes ()) surrounding block
  fun prepare_scope_body surrounding body =
    #2 (lexical_scopes ()) surrounding body

  fun build_cpc_binder name (variables, body) =
    let val kind = case name of "forall" => Forall | "exists" => Exists
          | _ => Lambda
    in close_scope (!(cpc_bound_variables ()))
      {kind = kind, variables = variables, body = body} end

  (* A contraction is proved with fresh variables for its already evaluated
     operands, then instantiated once. The kernel never substitutes through
     an expanded value, and every occurrence receives the same DAG root. *)
  fun open_cpc_closure term args
      ({parameters, body, definitions, heads, ...} : closure) =
    let
      val (actual, extra) = Lib.split_after (List.length parameters) args
      val initial = Term.list_mk_comb
        (Term.list_mk_abs (parameters, body), parameters)
      fun beta target =
        if Term.is_abs (Term.rator target) then Thm.BETA_CONV target
        else Conv.THENC (Conv.RATOR_CONV beta, Thm.BETA_CONV) target
      val values = ListPair.mapEq (fn (redex, residue) =>
        {redex = redex, residue = residue}) (parameters, actual) @ heads
      val first = Thm.INST values (beta initial)
      fun right proof = boolSyntax.rhs (Thm.concl proof)
      fun reduce _ _ _ [] proof = proof
        | reduce values images current ((variable, argument) :: rest) proof =
            let
              val (continuation, _) = boolSyntax.dest_let current
              val fresh = Term.genvar (Term.type_of argument)
              val small = pairLib.let_CONV
                (boolSyntax.mk_let (continuation, fresh))
              val residue = if is_binder argument then
                  substitute_view images argument
                else Term.subst images argument
              val values = {redex = fresh, residue = residue} :: values
              val images = {redex = variable, residue = residue} :: images
              val next = Thm.INST values small
            in reduce values images (right small) rest (Thm.TRANS proof next)
            end
      val opened = reduce values values body definitions first
      val applied = List.foldl (fn (arg, eq) => Thm.AP_THM eq arg) opened extra
    in Thm.TRANS (Thm.ALPHA term (boolSyntax.lhs (Thm.concl applied))) applied end

  fun closure_recipe function =
    case SmtPointerTable.lookup (!(cpc_closed_functions ())) function of
      SOME recipe => SOME recipe
    | NONE =>
        if not (has_cpc_closures ()) then NONE
        else Option.map (#2 o List.hd) (Redblackmap.peek
          (!(cpc_closures ()), #term (proof_alpha ()) function))

  fun closure_use term =
    if Term.is_comb term then
      let val (head, args) = boolSyntax.strip_comb term in
        if Term.is_abs head then
          Option.map (fn recipe => (args, recipe)) (closure_recipe head)
        else NONE
      end
    else NONE

  fun cpc_closure_application term =
    case closure_use term of
      SOME (args, recipe as {parameters, ...}) =>
        if List.length args >= List.length parameters then
          SOME (fn () => open_cpc_closure term args recipe)
        else NONE
    | NONE => NONE

  fun contains_compact term =
    if not (has_cpc_closures ()) then false
    else
      let
        val memo = cpc_term_table ()
        fun visit tm = SmtPointerTable.memo memo tm (fn () =>
          if is_binder tm then
            closed_function tm orelse
            (case open_binder tm of
               SOME {body, ...} => visit body
             | NONE => visit (#body (binder_view tm)))
          else if Term.is_comb tm then
            Option.isSome (closure_use tm) orelse
            let val (f, x) = Term.dest_comb tm in visit f orelse visit x end
          else false)
      in visit term end

  (* A source let can make a captured function into a lambda. Open only
     the affected closure path before substituting its application, and
     recover the ordinary shared view when that application leaves scope. *)
  fun open_owned_syntax root =
    let
      val memo = cpc_term_table ()
      fun walk tm = SmtPointerTable.memo memo tm (fn () =>
        case cpc_closure_application tm of
          SOME open_term => walk (boolSyntax.rhs (Thm.concl (open_term ())))
        | NONE =>
            if Term.is_comb tm andalso not (is_binder tm) then
              let
                val (f, x) = Term.dest_comb tm
                val f' = walk f
                val x' = walk x
              in
                if Portable.pointer_eq (f, f') andalso
                   Portable.pointer_eq (x, x') then tm
                else intern_cpc_term (Term.mk_comb (f', x'))
              end
            else tm)
    in walk root end

  fun substitute_syntax false substitutions root =
        substitute_view substitutions root
    | substitute_syntax true substitutions root =
        let
          fun expand tm = Option.map (fn opened =>
            boolSyntax.rhs (Thm.concl (opened ()))) (cpc_closure_application tm)
          fun apply domains (f, f', x') =
            if Term.is_abs f' andalso
               (let val (head, _) = boolSyntax.strip_comb f
                in Term.is_var head andalso HOLset.member (domains, head)
                end) then SOME (open_owned_syntax (beta_syntax f' x'))
            else NONE
        in substitute_cpc_syntax expand close_scope apply
          (!(cpc_bound_variables ())) substitutions root end
  and beta_syntax function argument =
    let
      val {kind, variables, body} = binder_view function
      val retained = reclose {kind = kind, variables = List.tl variables,
        body = body}
    in substitute_view
      [{redex = List.hd variables, residue = argument}] retained end

  fun keep_closure term = Term.is_abs term andalso
    Option.isSome (closure_recipe term)

  fun abstract_binder_data variables roots =
    project_binder_parts keep_closure variables roots

  fun cpc_pair_memo () =
    let
      fun hint depth (l, r) = 0w97 * SmtReplayImport.pointer_code depth l +
        SmtReplayImport.pointer_code depth r
      fun same ((l, r), (x, y)) =
        Portable.pointer_eq (l, x) andalso Portable.pointer_eq (r, y)
    in SmtPointerTable.memo_deepening
      {hint = hint, same = same, depth = 4, initial = 7, plateau = 4093} end

  (* Keep unchanged independent siblings out of kernel abstraction while
     a dependent application settles into its new lexical scope. *)
  fun project_common_binder_parts variables left right =
    let
      val memo = cpc_pair_memo ()
      val restore = ref []
      val free_vars = binder_free_variables ()
      val bound = HOLset.fromList Term.var_compare variables
      fun ordinary tm = Term.is_comb tm andalso
        not (Term.is_abs (#1 (boolSyntax.strip_comb tm)))
      fun project (key as (l, r)) = memo key (fn () =>
        if Portable.pointer_eq (l, r) andalso
           (Term.is_comb l orelse Term.is_abs l) andalso
           HOLset.isEmpty (HOLset.intersection (bound, free_vars l)) then
          let val name = Term.genvar (Term.type_of l) in
            restore := {redex = name, residue = l} :: !restore;
            (name, name)
          end
        else if ordinary l andalso ordinary r then
          let
            val (f, x) = Term.dest_comb l
            val (g, y) = Term.dest_comb r
            val (f', g') = project (f, g)
            val (x', y') = project (x, y)
            fun apply original old_f old_x new_f new_x =
              if Portable.pointer_eq (old_f, new_f) andalso
                 Portable.pointer_eq (old_x, new_x) then original
              else Term.mk_comb (new_f, new_x)
          in (apply l f x f' x', apply r g y g' y') end
        else key)
      val endpoints = project (left, right)
    in (endpoints, !restore) end

  fun lift_binder kind variables theorem =
    let
      val lift = case kind of Forall => Drule.FORALL_EQ
        | Exists => Drule.EXISTS_EQ | Lambda => Thm.ABS
    in List.foldr (fn (v, proof) => lift v proof) theorem variables end

  (* Restore independent operands after a native proof on a projected
     template, retaining the nominal syntax of the small projected term. *)
  fun restore_binder_views [] theorem = theorem
    | restore_binder_views restore theorem =
        let
          val checked = Thm.INST restore theorem
          val expected = substitute_syntax false restore (Thm.concl theorem)
        in Thm.EQ_MP (Thm.ALPHA (Thm.concl checked) expected) checked end

  (* Compare terms structurally before opening. Thus agreement between two
     compact views never sends a shared body through kernel abstraction as
     a tree. Opening is reserved for a differing application at a boundary. *)
  fun align_cpc_binders left right =
    let
      val memo = cpc_pair_memo ()
      val openings = cpc_term_table ()
      fun endpoint proof = boolSyntax.rhs (Thm.concl proof)
      fun at_ends l r proof =
        let val (x, y) = boolSyntax.dest_eq (Thm.concl proof)
        in Thm.TRANS (Thm.ALPHA l x) (Thm.TRANS proof (Thm.ALPHA y r)) end
      fun expose tm NONE = Thm.REFL tm
        | expose tm (SOME open_term) =
            SmtPointerTable.memo openings tm open_term
      fun align (key as (l, r)) =
        if Portable.pointer_eq (l, r) then Thm.REFL l
        else memo key (fn () =>
          case (cpc_closure_application l, cpc_closure_application r) of
            (NONE, NONE) =>
              if is_binder l andalso is_binder r then
                (Thm.ALPHA l r handle Feedback.HOL_ERR _ => under l r)
              else if Term.is_comb l andalso Term.is_comb r then
                let
                  val (f, x) = Term.dest_comb l
                  val (g, y) = Term.dest_comb r
                in at_ends l r (Thm.MK_COMB (align (f, g), align (x, y))) end
              else Thm.ALPHA l r
          | (left_open, right_open) =>
              let
                fun opened () =
                  let val lp = expose l left_open and rp = expose r right_open
                  in Thm.TRANS lp
                    (Thm.TRANS (align (endpoint lp, endpoint rp)) (Thm.SYM rp)) end
                fun argument_views () =
                  let
                    val (f, xs) = boolSyntax.strip_comb l
                    val (g, ys) = boolSyntax.strip_comb r
                    val head = Thm.ALPHA f g
                    val arguments = ListPair.mapEq align (xs, ys)
                  in at_ends l r (List.foldl (fn (arg, proof) =>
                    Thm.MK_COMB (proof, arg)) head arguments) end
              in
                case (left_open, right_open) of
                  (SOME _, SOME _) =>
                    (argument_views () handle Feedback.HOL_ERR _ => opened ()
                     | ListPair.UnequalLengths => opened ())
                | _ => opened ()
              end)
      and under l r =
        let
          val left = binder_view l
          val right = binder_view r
          val {kind, variables, body} = left
          val {kind = other, variables = rhs_vars, body = rhs_body} = right
          fun first ({kind, variables, body} : open_block) =
            (List.hd variables,
             reclose {kind = kind, variables = List.tl variables, body = body})
          val _ = if kind = other then () else
            raise ERR "align_cpc_binders" "different binder kinds"
          val (variables, body, rhs_vars, rhs_body) =
            if List.length variables = List.length rhs_vars then
              (variables, body, rhs_vars, rhs_body)
            else
              let val (lv, lb) = first left and (rv, rb) = first right
              in ([lv], lb, [rv], rb) end
          val common = List.map (Term.genvar o Term.type_of) variables
          fun rename old leaf = substitute_syntax false
            (ListPair.mapEq (fn (redex, residue) =>
              {redex = redex, residue = residue}) (old, common)) leaf
          fun finish (lhs, rhs) restore = at_ends l r (Thm.INST restore
            (lift_binder kind common
              (align (rename variables lhs, rename rhs_vars rhs))))
          val (parts, restore) = abstract_binder_data
            (variables @ rhs_vars) [body, rhs_body]
        in
          finish (Lib.pair_of_list parts) restore
          handle Feedback.HOL_ERR _ =>
            let val (ends, restore) = project_common_binder_parts
              (variables @ rhs_vars) body rhs_body
            in finish ends restore end
        end
    in align (left, right) end

  (* CPC names the leading binders explicitly. Use their lexical views
     for the mapping and close the renamed result through the same path
     as a parsed binder. The checked alignment also checks capture. *)
  fun alpha_equivalence source mappings =
    let
      val kind = case binder_kind source of
          SOME kind => kind
        | NONE => raise ERR "alpha_equiv" "expected a quantified source term"
      fun prefix tm reversed =
        if binder_kind tm = SOME kind then
          let val {variables, body, ...} = binder_view tm
          in prefix body (List.revAppend (variables, reversed)) end
        else (List.rev reversed, tm)
      val (bound, body) = prefix source []
      val count = List.length bound
      val _ = if List.length mappings = 2 * count then () else
        raise ERR "alpha_equiv" "binder mapping arity does not match source"
      val (old, variables) = Lib.split_after count mappings
      val _ = List.all Term.is_var old andalso same_variables (bound, old)
        orelse raise ERR "alpha_equiv" "source binders do not match CPC mapping"
      val _ = ListPair.allEq (fn (x, y) => Term.is_var y andalso
        Type.compare (Term.type_of x, Term.type_of y) = EQUAL) (old, variables)
        orelse raise ERR "alpha_equiv" "target CPC binders have the wrong type"
      val map = ListPair.foldlEq (fn (x, y, map) =>
        Redblackmap.insert (map, x, y))
        (Redblackmap.mkDict Term.var_compare) (old, variables)
      val replacement = List.map (fn (redex, residue) =>
        {redex = redex, residue = residue}) (Redblackmap.listItems map)
      val target = close_scope [] {kind = kind, variables = variables,
        body = substitute_view replacement body}
    in align_cpc_binders source target end

  (* The body proof remains under its original hypotheses. Project large
     independent operands before kernel abstraction, then restore them and
     discharge the reflexive equalities that justified the projection. *)
  fun bind_equality surrounding source theorem =
    let
      val {kind, variables, body} = binder_view source
      val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
      val target = close_scope surrounding
        {kind = kind, variables = variables, body = right}
      val destination = #body (binder_view target)
      val aligned = Thm.TRANS (align_cpc_binders body left)
        (Thm.TRANS theorem (align_cpc_binders right destination))
      val (parts, restore) = abstract_binder_parts variables [body, destination]
      val template = boolSyntax.mk_eq (Lib.pair_of_list parts)
      fun witness {redex, residue} =
        {redex = redex,
         residue = Thm.ASSUME (boolSyntax.mk_eq (residue, redex))}
      val projected = Thm.SUBST (List.map witness restore) template aligned
      val _ = if Term.aconv template (Thm.concl projected) then ()
        else raise ERR "bind_equality" "independent operand projection failed"
      val proof = Thm.INST restore (lift_binder kind variables projected)
      fun discharge ({redex = _, residue}, thm) =
        let
          val reflexive = Thm.REFL residue
          val hypothesis = Thm.concl reflexive
          val discharged = Drule.PROVE_HYP reflexive thm
        in
          if HOLset.member (Thm.hypset theorem, hypothesis)
          then Drule.ADD_ASSUM hypothesis discharged else discharged
        end
      val lifted = List.foldl discharge proof restore
      val (l, r) = boolSyntax.dest_eq (Thm.concl lifted)
    in Thm.TRANS (Thm.ALPHA source l)
      (Thm.TRANS lifted (Thm.ALPHA r target)) end

  (* Compare the derived formula with the caller's formula while its
     independent operands are still variables. Restore the original values
     only after the checked alignment. They may occur at different positions
     in a generated application and in the caller's open syntax. *)
  fun align_projected_binders restore theorem target =
    let
      val replacements = cpc_term_table ()
      val free_vars = binder_free_variables ()
      val _ = List.app (fn {redex, residue} =>
        SmtPointerTable.insert replacements residue redex) restore
      fun project bound =
        let
          val seen = cpc_term_table ()
          fun preserve tm =
            if is_binder tm andalso not (keep_closure tm) then
              let
                val {kind, variables, body} = binder_view tm
                val opened = project (HOLset.addList (bound, variables)) body
              in
                if Portable.pointer_eq (body, opened) then tm
                else reclose {kind = kind, variables = variables, body = opened}
              end
            else if Term.is_comb tm then
              let
                val (f, x) = Term.dest_comb tm
                val f' = visit f
                val x' = visit x
              in
                if Portable.pointer_eq (f, f') andalso
                   Portable.pointer_eq (x, x') then tm
                else Term.mk_comb (f', x')
              end
            else tm
          and visit tm = SmtPointerTable.memo seen tm (fn () =>
            case SmtPointerTable.lookup replacements tm of
              SOME slot =>
                if HOLset.isEmpty (HOLset.intersection (bound, free_vars tm))
                then slot else preserve tm
            | NONE => preserve tm)
        in visit end
      val projected = if List.null restore then target
        else project Term.empty_varset target
      val aligned = Thm.EQ_MP
        (align_cpc_binders (Thm.concl theorem) projected) theorem
      val checked = Thm.INST restore aligned
    in Thm.EQ_MP (Thm.ALPHA (Thm.concl checked) target) checked end

  (* After partial specialization an application that no longer
     depends on the remaining binders also left scope. Transport the
     independent pieces through the small abstraction template. *)
  fun transport_independent visit surrounding tm
      ({kind, variables, body} : open_block) =
    let
      val (parts, holes) = abstract_binder_parts
        (variables @ surrounding) [body]
      val visits = List.map (fn {redex, residue} =>
        (redex, residue, visit residue)) holes
      fun witness (redex, residue, step) =
        {redex = redex, residue = Option.getOpt (step, Thm.REFL residue)}
      fun image (redex, residue, step) =
        {redex = redex, residue = case step of
           NONE => residue | SOME eq => boolSyntax.rhs (Thm.concl eq)}
    in
      if List.exists (Option.isSome o #3) visits then
        let
          val leaf = List.hd parts
          val marker = Term.genvar (Term.type_of tm)
          val template = boolSyntax.mk_eq
            (marker, bind kind (variables, leaf))
          val proof = Thm.SUBST
            ({redex = marker, residue = Thm.REFL tm} ::
             List.map witness visits) template (Thm.REFL tm)
          val result = boolSyntax.rhs (Thm.concl proof)
          val opened = substitute_syntax false (List.map image visits) leaf
          val expected = reclose {kind = kind, variables = variables,
            body = opened}
        in SOME (Thm.TRANS proof (Thm.ALPHA result expected)) end
      else NONE
    end

  (* Open applications that leave their scope. Within remaining binders,
     transport independent operands and keep dependent ones compact. *)
  fun open_cpc_applications_except keep term =
    if not (contains_compact term) then Thm.REFL term
    else
      let
        (* A directly printed instance may already own the opened DAG. *)
        fun canonical proof =
          let val ordinary = boolSyntax.rhs (Thm.concl proof) in
            Thm.TRANS proof (align_cpc_binders ordinary
              (intern_cpc_term ordinary))
          end
        fun in_scope surrounding =
          let
            val memo = cpc_term_table ()
            fun walk tm = SmtPointerTable.memo memo tm (fn () =>
              if keep tm then NONE
              else case cpc_closure_application tm of
                SOME open_term =>
                  let
                    val proof = open_term ()
                    val result = boolSyntax.rhs (Thm.concl proof)
                  in SOME (case walk result of
                       NONE => proof | SOME next => Thm.TRANS proof next) end
              | NONE =>
                  if is_binder tm andalso not (closed_function tm) then
                    Option.mapPartial (normalize_scope tm) (open_binder tm)
                  else if Term.is_comb tm then
                    let val (f, x) = Term.dest_comb tm in
                      case (walk f, walk x) of
                        (NONE, NONE) => NONE
                      | (SOME feq, NONE) => SOME (Thm.AP_THM feq x)
                      | (NONE, SOME xeq) => SOME (Thm.AP_TERM f xeq)
                      | (SOME feq, SOME xeq) => SOME (Thm.MK_COMB (feq, xeq))
                    end
                  else NONE)
            and normalize_scope tm block =
              let
                val independent = transport_independent
                  (Option.map canonical o walk) surrounding tm block
                val binder = case independent of
                    SOME proof => boolSyntax.rhs (Thm.concl proof)
                  | NONE => tm
                val {kind, variables, body} = Option.getOpt
                  (open_binder binder, block)
                val opened = case in_scope (variables @ surrounding) body of
                    NONE => body
                  | SOME proof => boolSyntax.rhs (Thm.concl proof)
                val target = close_scope surrounding
                  {kind = kind, variables = variables, body = opened}
              in
                if Term.aconv binder target then independent
                else
                  let val next = align_cpc_binders binder target
                  in SOME (case independent of
                       NONE => next | SOME proof => Thm.TRANS proof next) end
              end
          in walk end
      in
        case in_scope [] term of
          NONE => Thm.REFL term
        | SOME proof => canonical proof
      end

  val open_cpc_applications = open_cpc_applications_except (Lib.K false)

  (* Cut the native universal spine at the CPC block boundary. Construct
     the selection proof on a small predicate and restore independent DAGs
     only after the kernel has finished with the binders. *)
  fun build_skolemization count quantified =
    let
      fun split 0 tm = ([], tm)
        | split remaining tm =
            let
              val {variables, body, ...} = binder_view tm
              val size = List.length variables
            in
              if remaining < size then
                let val (outer, inner) = Lib.split_after remaining variables
                in (outer, reclose
                  {kind = Forall, variables = inner, body = body}) end
              else
                let val (rest, leaf) = split (remaining - size) body
                in (variables @ rest, leaf) end
            end
      val (variables, body) = split count quantified
      val (parts, restore) = abstract_binder_parts variables [body]
      val source = boolSyntax.mk_neg (bind Forall (variables, List.hd parts))
      val {theorem, choices} =
        CPC_Proof.cpc_skolem_selection count (Thm.ASSUME source)
      fun restore_choice ({redex, residue}, (values, witnesses)) =
        let
          val (variable, predicate) = boolSyntax.dest_select residue
          val _ = remember_binder (Term.rand residue)
            {kind = Lambda, variables = [variable], body = predicate}
          val witness = if List.null values then residue
            else substitute_view values residue
        in ({redex = redex, residue = witness} :: values,
            witness :: witnesses) end
      val (substitutions, reversed) =
        List.foldl restore_choice (restore, []) choices
      val witnesses = List.rev reversed
      fun prove () =
        let
          val selected = Thm.INST substitutions (Thm.DISCH source theorem)
          val derived = List.foldl (fn (witness, thm) =>
            Drule.PROVE_HYP (Thm.REFL witness) thm) selected witnesses
          val antecedent = #1 (boolSyntax.dest_imp (Thm.concl derived))
          val checked = Thm.MP derived (Thm.ASSUME antecedent)
          val values = ListPair.mapEq (fn (redex, residue) =>
            {redex = redex, residue = residue}) (variables, witnesses)
          val target = boolSyntax.mk_neg (substitute_view values body)
          val anchored = Thm.EQ_MP
            (align_cpc_binders (Thm.concl checked) target) checked
          (* Open packed applications in the specialized body while
             preserving the choice terms named by the proof. *)
          fun keep tm = List.exists (fn witness =>
            Portable.pointer_eq (witness, tm)) witnesses
        in Thm.DISCH antecedent
             (Conv.CONV_RULE (open_cpc_applications_except keep) anchored) end
    in {witnesses = witnesses, rule = Susp.delay prove} end

  type skolem_recipe = {witnesses : Term.term list, rule : Thm.thm Susp.susp}

  (* These proof-local entries own only a discharged rule. Each use
     supplies its own checked premise and retains its hypotheses. *)
  val cpc_skolemizations = parse_table (fn () => cpc_term_table () :
    (int * open_block option * skolem_recipe) list SmtPointerTable.table)

  fun cpc_skolemization count quantified =
    let
      val table = !(cpc_skolemizations ())
      val view = open_binder quantified
      fun same_view (NONE, NONE) = true
        | same_view (SOME left, SOME right) = Portable.pointer_eq (left, right)
        | same_view _ = false
      val entries = Option.getOpt (SmtPointerTable.lookup table quantified, [])
      val {witnesses, rule} =
        case List.find (fn (size, saved, _) =>
               count = size andalso same_view (view, saved)) entries of
          SOME (_, _, result) => result
        | NONE =>
            let val result = build_skolemization count quantified
            in SmtPointerTable.insert table quantified
                 ((count, view, result) :: entries);
               result end
      fun prove premise =
        let
          val derived = Susp.force rule
          val antecedent = #1 (boolSyntax.dest_imp (Thm.concl derived))
        in Thm.MP derived (Thm.EQ_MP
             (align_cpc_binders (Thm.concl premise) antecedent) premise) end
    in {witnesses = witnesses, prove = prove} end

  fun specialization_arguments args
      ({kind, variables, body} : open_block) =
    let
      val _ = if kind = Forall then () else
        raise ERR "specialize_cpc" "expected a universal quantifier"
      val count = Int.min (List.length variables, List.length args)
      val (actual, remaining) = Lib.split_after count args
      val (consumed, retained) = Lib.split_after count variables
      fun assignments formals = ListPair.mapEq (fn (redex, residue) =>
        {redex = redex, residue = residue}) (formals, actual)
      fun expected () = substitute_view (assignments consumed)
        (reclose {kind = kind, variables = retained, body = body})
    in (actual, remaining, assignments, expected) end

  (* Ordinary SPECL still proves the instance. Its retained blocks may
     acquire sharing because two formerly distinct operands now coincide. *)
  fun finish_ordinary_specialization args premise theorem =
    let
      val memo = cpc_term_table ()
      fun has_scope tm = SmtPointerTable.memo memo tm (fn () =>
        is_binder tm orelse (Term.is_comb tm andalso
          let val (f, x) = Term.dest_comb tm
          in has_scope f orelse has_scope x end))
      fun retains 0 tm = has_scope tm
        | retains n tm =
            let
              val {variables, body, ...} = binder_view tm
              val size = List.length variables
            in size > n orelse retains (n - size) body end
      fun instance [] tm = tm
        | instance args tm =
            let val (_, remaining, _, expected) =
              specialization_arguments args (binder_view tm)
            in instance remaining (expected ()) end
      val source = Thm.concl premise
    in
      if retains (List.length args) source then
        let
          val opened = instance args source
          val target = prepare_scope_body [] opened
          val bridge = Thm.TRANS (Thm.ALPHA (Thm.concl theorem) opened)
            (align_cpc_binders opened target)
        in Thm.EQ_MP bridge theorem end
      else theorem
    end

  (* Specialization on a compact projection avoids copying independent
     operands. Reattach the exact capture-safe syntax view of the remaining
     scope, even when its next binder has a different kind. *)
  fun specialize_cpc args premise =
    let
      fun specialize [] premise = premise
        | specialize args premise =
            let
              val source = Thm.concl premise
              val block as {variables, body, ...} = binder_view source
              val (actual, remaining, assignments, expected) =
                specialization_arguments args block
              val (parts, restore) = abstract_binder_parts variables [body]
              val template = bind Forall (variables, List.hd parts)
              val fresh = List.map (Term.genvar o Term.type_of) actual
              val equation = Thm.INST (assignments fresh @ restore)
                (Thm.DISCH template
                  (Drule.SPECL fresh (Thm.ASSUME template)))
              val checked = Thm.MP equation premise
              val theorem = Thm.EQ_MP
                (Thm.ALPHA (Thm.concl checked) (expected ())) checked
            in specialize remaining theorem end
      val result = specialize args premise
    in Conv.CONV_RULE open_cpc_applications result end

  fun beta_cpc term =
    case closure_use term of
      SOME _ => raise Conv.UNCHANGED
    | NONE =>
        let
          val (function, argument) = Term.dest_comb term
          val {kind, variables, body} = binder_view function
          val _ = if kind = Lambda then () else
            raise ERR "beta_cpc" "expected an abstraction"
          val (parts, restore) = abstract_binder_parts variables [body]
          val placeholder = Term.genvar (Term.type_of argument)
          val projected = Term.mk_comb
            (bind Lambda (variables, List.hd parts), placeholder)
          val proof = Thm.INST
            ({redex = placeholder, residue = argument} :: restore)
            (Thm.BETA_CONV projected)
          val (left, right) = boolSyntax.dest_eq (Thm.concl proof)
          val body = beta_syntax function argument
          val aligned = Thm.TRANS (Thm.ALPHA term left)
            (Thm.TRANS proof (Thm.ALPHA right body))
        in Thm.TRANS aligned (open_cpc_applications body) end

  (* Traverse source beta redexes by DAG node, leaving the administrative
     applications of generated functions opaque even when unsaturated.
     Use the same independent projection as specialization under binders. *)
  fun beta_cpc_depth term =
    let
      fun right proof = boolSyntax.rhs (Thm.concl proof)
      fun at_left source proof = Thm.TRANS
        (Thm.ALPHA source (boolSyntax.lhs (Thm.concl proof))) proof
      fun anchor target proof = Thm.TRANS proof
        (align_cpc_binders (right proof) target)
      fun in_scope surrounding =
        let
          val memo = cpc_term_table ()
          fun walk tm = SmtPointerTable.memo memo tm (fn () =>
            if is_binder tm andalso not (closed_function tm) then
              under tm (binder_view tm)
            else if Term.is_comb tm then
              case closure_use tm of
                SOME (args, {source_beta, ...}) =>
                  if source_beta orelse List.exists Term.is_abs args then
                    (case cpc_closure_application tm of
                       NONE => NONE
                     | SOME open_term =>
                         let val first = open_term () in
                           Option.map (fit o (fn step => Thm.TRANS first step))
                             (walk (right first))
                         end)
                  else NONE
              | NONE =>
                  let val (f, x) = Term.dest_comb tm in
                    if Term.is_abs f then SOME (contract tm)
                    else
                      case (walk f, walk x) of
                        (NONE, NONE) => NONE
                      | (fstep, xstep) =>
                          let
                            val application = Thm.MK_COMB
                              (Option.getOpt (fstep, Thm.REFL f),
                               Option.getOpt (xstep, Thm.REFL x))
                            val result = right application
                          in
                            SOME (at_left tm
                              (if Term.is_abs (Term.rator result) then
                                 case walk result of
                                   SOME rest => Thm.TRANS application rest
                                 | NONE => application
                               else application))
                          end
                  end
            else NONE)
          and fit proof =
            if List.null surrounding then proof
            else anchor (prepare_scope_body surrounding (right proof)) proof
          and contract tm =
            let val beta = beta_cpc tm in
              fit (case walk (right beta) of
                     SOME rest => Thm.TRANS beta rest | NONE => beta)
            end
          and under tm block =
            let
              val independent = transport_independent walk surrounding tm block
              val current = Option.getOpt (Option.map right independent, tm)
              val {kind, variables, body} = Option.getOpt
                (open_binder current, block)
              val nested = in_scope (variables @ surrounding)
            in
              case nested body of
                NONE => independent
              | SOME step =>
                  let
                    val target = close_scope surrounding
                      {kind = kind, variables = variables, body = right step}
                    val destination = #body (binder_view target)
                    val ((l, r), restore) =
                      project_common_binder_parts variables body destination
                    val proof = anchor r
                      (if Portable.pointer_eq (l, body) then step
                       else Option.getOpt (nested l, Thm.REFL l))
                    val lifted = at_left current (Thm.INST restore
                      (lift_binder kind variables proof))
                    val next = Thm.TRANS lifted
                      (Thm.ALPHA (right lifted) target)
                  in SOME (case independent of
                       SOME first => Thm.TRANS first next | NONE => next) end
            end
        in walk end
    in Option.getOpt (in_scope [] term, Thm.REFL term) end

  (* Quoting is lexical for ordinary user symbols, but quoted spellings of
     syntax and baseline theory names denote separate user symbols.  Keep the
     baseline, source/query, and proof-declaration provenances separate.
     Thus a proof cannot shadow a builtin or duplicate its own declaration. *)
  val cpc_reserved_symbols =
    parse_input (fn () => (HOLset.empty String.compare))
  val cpc_source_term_symbols =
    parse_table (fn () => (HOLset.empty String.compare))
  val cpc_source_sort_symbols =
    parse_table (fn () => (HOLset.empty String.compare))
  val cpc_proof_term_symbols =
    parse_table (fn () => (HOLset.empty String.compare))
  val cpc_proof_sort_symbols =
    parse_table (fn () => (HOLset.empty String.compare))

  fun set_member set item = HOLset.member (set, item)

  fun quoted_symbol_key token =
    case SmtLib_Parser.proof_quoted_symbol_token token of
      SOME name =>
        if set_member (!(cpc_reserved_symbols ())) name then token else name
    | NONE => token

  (* Provenance follows the same semantic key as term elaboration.  In
     particular, an ordinary user symbol has one entry whether cvc5 prints
     it as [foo] or [|foo|]. *)
  fun provenance_key name = quoted_symbol_key name

  fun lookup_definition name =
    Redblackmap.peek (!(cpc_definitions ()), provenance_key name)

  fun lookup_term_provenance name =
    case lookup_definition name of
      SOME (Definition {value = TermAlias {located, ...}, ...}) =>
        SOME (#provenance (Susp.force located))
    | _ => NONE

  fun lookup_located_cpc_list name =
    case lookup_definition name of
      SOME (Definition {value = ListAlias terms, ...}) =>
        SOME (Susp.force terms)
    | _ => NONE

  fun lookup_cpc_list name =
    Option.map (List.map (fn (item : located_term) => #term item))
      (lookup_located_cpc_list name)

  fun cpc_list_names () =
    Redblackmap.foldr
      (fn (name, Definition {value = ListAlias _, ...}, names) =>
           name :: names
        | (_, _, names) => names) [] (!(cpc_definitions ()))

  (* Follow raw list aliases in their own declaration scopes. The splice
     keeps each operand in the same scope as the list that supplied it. *)
  fun lookup_raw_definition bind context name =
    let
      fun resolve ({definitions, ...} : term_context) name =
        case Redblackmap.peek (definitions, provenance_key name) of
          SOME (Definition {raw, value, context}) =>
            let
              fun body () =
                case raw of
                  RawAtom alias => resolve context alias
                | _ => NONE
              val empty =
                case value of
                  TermAlias {empty = SOME test, ...} => test ()
                | _ => false
            in
              if empty then SOME (RawAtom "@bv_empty", bind context)
              else case body () of
                SOME resolved => SOME resolved
              | NONE => SOME (raw, bind context)
            end
        | NONE => NONE
    in resolve context name end

  val cpc_fp_private_parse_avoid =
    parse_table (fn () => ([] : Term.term list))
  val cpc_fp_private_name_index =
    parse_table (fn () => (HOLset.empty String.compare))
  val cpc_fp_private_allocated = parse_table (fn () => Term.empty_varset)
  val cpc_source_variables =
    parse_table (fn () => (Redblackmap.mkDict Term.var_compare))
  val cpc_lexical_variables =
    parse_table (fn () => (Redblackmap.mkDict Term.var_compare))
  val cpc_declared_variables =
    parse_table (fn () => (Redblackmap.mkDict Term.var_compare))
  val cpc_source_images = parse_table (fn () => Term.empty_varset)
  val cpc_source_free_variables =
    parse_input (fn () => Susp.delay (fn () => Term.empty_varset))
  val cpc_reserved_source_scope =
    parse_table (fn () => ([] : Term.term list))

  fun reserve_cpc_name term =
    cpc_fp_private_parse_avoid () := term :: !(cpc_fp_private_parse_avoid ())

  fun cpc_occupied_names () =
    case !(cpc_fp_private_parse_avoid ()) of
      [] => !(cpc_fp_private_name_index ())
    | pending =>
        (* Ordinary declarations only queue names. Index pending
           reservations when a caller needs to choose a fresh name. *)
        let
          val names = List.foldl
            (fn (term, names) => HOLset.add (names, #1 (Term.dest_var term)))
            (!(cpc_fp_private_name_index ())) pending
          val _ = cpc_fp_private_name_index () := names
          val _ = cpc_fp_private_parse_avoid () := []
        in names end

  fun cpc_variant variable =
    let
      val occupied = cpc_occupied_names ()
      val sources = Susp.force (!(cpc_source_free_variables ()))
      (* [variant] with no avoid list still checks the constant signature.
         Reserve names at every type, just as the full avoid list did. *)
      fun next variable =
        let val candidate = Term.variant [] variable
            val (name, ty) = Term.dest_var candidate
        in if HOLset.member (occupied, name) orelse
              HOLset.member (sources, candidate) then
             next (Term.mk_var (name ^ "'", ty))
           else candidate
        end
    in next variable end

  (* Descriptors, lexical bindings and proof declarations have separate
     identities, but must all avoid the same allocated images, private
     markers and free source variables. Memoize within each namespace so
     a later variable cannot alias an earlier collision's renamed image. *)
  fun cpc_source_variable variables specification =
    let val original = Term.mk_var specification in
      case Redblackmap.peek (!variables, original) of
        SOME variable => variable
      | NONE =>
          let
            val variable =
              if HOLset.member (!(cpc_fp_private_allocated ()), original) orelse
                 HOLset.member (!(cpc_source_images ()), original) orelse
                 HOLset.member
                   (Susp.force (!(cpc_source_free_variables ())), original)
              then cpc_variant original
              else original
            val _ = variables := Redblackmap.insert
              (!variables, original, variable)
            val _ = cpc_source_images () :=
              HOLset.add (!(cpc_source_images ()), variable)
            val _ = reserve_cpc_name variable
          in variable end
    end

  fun cpc_symbol_key where_ token =
    case SmtLib_Parser.proof_string_token token of
      SOME _ => raise ERR where_ "string literal used as a symbol"
    | NONE => quoted_symbol_key token

  fun cpc_semantic_token token =
    case SmtLib_Parser.proof_string_token token of
      SOME _ => token
    | NONE => quoted_symbol_key token

  fun cpc_get_token get_token () = cpc_semantic_token (get_token ())

  fun parse_cpc_type get_token tydict =
    SmtLib_Parser.parse_type (cpc_get_token get_token) tydict

  fun parse_cpc_type_list get_token tydict =
    SmtLib_Parser.parse_type_list (cpc_get_token get_token) tydict

  fun cpc_symbol_name where_ token =
    SmtLib_Parser.proof_symbol_text (cpc_symbol_key where_ token)

  fun cpc_id_initial c =
    ((#"a" <= c andalso c <= #"z") orelse
     (#"A" <= c andalso c <= #"Z")) orelse
    List.exists (Lib.equal c)
      [#"~", #"!", #"@", #"$", #"%", #"^", #"&", #"*", #"_",
       #"-", #"+", #"=", #"<", #">", #".", #"?", #"/"]

  fun cpc_simple_symbol text =
    String.size text > 0 andalso
    cpc_id_initial (String.sub (text, 0)) andalso
    CharVector.all (fn c => cpc_id_initial c orelse Char.isDigit c) text

  (* CPC command and premise IDs use the @-prefixed identifier production,
     not the wider atom production and never the String-token production.
     Apply the ordinary symbol key only after checking the original token
     kind and spelling.  Thus [@p] and [|@p|] share a key unless [@p] is a
     reserved symbol, whose quoted spelling remains a distinct symbol. *)
  fun cpc_id_key where_ description token =
    case SmtLib_Parser.proof_string_token token of
      SOME _ => raise ERR where_
        ("string literal is not a valid CPC " ^ description)
    | NONE =>
        let val text = SmtLib_Parser.proof_symbol_text token in
          if cpc_simple_symbol text andalso String.size text > 1 andalso
             String.sub (text, 0) = #"@"
          then quoted_symbol_key token
          else raise ERR where_
            ("invalid CPC " ^ description ^ " '" ^ text ^ "'")
        end

  val cpc_term_syntax_names =
    ["_", "!", "as", "let", "forall", "exists", "lambda", "match", "par"]

  (* cvc5's @var production is the one CPC context whose name is serialized
     as an SMT-LIB String token.  Decode it to the corresponding HOL name;
     no ordinary identifier position receives this exception. *)
  fun cpc_var_name token =
    case SmtLib_Parser.proof_string_token token of
      SOME name => name
    | NONE =>
        (case SmtLib_Parser.proof_quoted_symbol_token token of
           SOME name => name
         | NONE =>
             if cpc_simple_symbol token andalso
                not (List.exists (Lib.equal token) cpc_term_syntax_names)
             then token
             else raise ERR "cpc_var_name" "invalid CPC variable name")

  fun parse_cpc_var get_token tydict =
    let
      val name = cpc_var_name (get_token ())
      val ty = parse_cpc_type get_token tydict
      val _ = Library.expect_token ")" (get_token ())
    in cpc_source_variable (cpc_source_variables ()) (name, ty) end

  (* cvc5's private FP bit-blaster symbols: a sort, then at most one
     floating-point operand. *)
  val cpc_fp_private_names =
    ["@fp.SIGN", "@fp.EXPONENT", "@fp.SIGNIFICAND", "@fp.ZERO", "@fp.NAN",
     "@fp.INF"]

  (* The CPC operators that have a sort among their operands, with the number
     of term operands before it. *)
  fun cpc_sort_operand "as" = SOME 1
    | cpc_sort_operand token =
        (* Asked for every application: one test settles the usual name,
           which does not start with "@". *)
        if not (String.isPrefix "@" token) then NONE
        else if token = "@const" then SOME 1
        else if token = "@witness_string_length" orelse
                List.exists (Lib.equal token) cpc_fp_private_names
        then SOME 0
        else NONE

  fun cpc_source_let (bindings, body) =
    substitute_syntax true (List.map (fn (_, redex, residue) =>
      {redex = redex, residue = residue}) bindings) body

  val cpc_cfg : SmtLib_Parser.parser_cfg = {
    mk_let_bindings = SmtLib_Parser.smtlib_mk_let_bindings,
    mk_let = cpc_source_let,
    mk_let_var = Term.genvar o Lib.snd,
    bind_let = NONE,
    lambda_body_position = Lib.I,
    with_binder_body = with_cpc_binders,
    mk_lambda = Term.list_mk_abs,
    build_binder = fn name => fn _ => build_cpc_binder name,
    mk_bound_var = fn spec =>
      cpc_source_variable (cpc_lexical_variables ()) spec,
    record_bound_sort = fn _ => fn _ => (),
    lookup_binder_list = lookup_cpc_list,
    record_binder_block = record_cpc_binder_block,
    parse_term_head = fn head => fn get_token => fn tydict =>
      if head = "@var" then SOME (parse_cpc_var get_token tydict) else NONE,
    parse_indexed_head = fn _ => fn _ => NONE,
    unknown_term_head = fn _ => fn _ => fn _ => fn _ => NONE,
    apply_operator = NONE,
    symbol_key = quoted_symbol_key,
    type_symbol_key = quoted_symbol_key,
    parse_choice = false,
    parse_lambda = true,
    sort_operand = cpc_sort_operand
  }

  (* Source terms are supplied by the caller, not recovered by probing
     dictionary callbacks. Keep this scope separate from per-parse avoids.
     The all-variable scan is only needed for private FP marker freshness. *)
  val cpc_fp_private_source_avoid =
    parse_input (fn () => ((fn () => []) : unit -> Term.term list))

  fun cpc_fp_private_source_vars terms =
    let
      val variables = ref Term.empty_varset
      fun inspect term =
        if Term.is_var term then
          variables := HOLset.add (!variables, term)
        else ()
      (* These are exactly the permitted legacy proof Sources, already
         subject to this same binder-opening policy during final marker
         exclusion. Reuse its prospective raw admission, never open a large
         opaque binder to obtain freshness metadata. Bound names need not
         be reserved: kernel instantiation is capture-avoiding. *)
      (* Same DAG metric/limit and diagnostic as legacy final Source marker
         exclusion; do not introduce a new freshness admission policy. *)
      fun collect term =
        if Term.is_var term then inspect term
        else
          let val scan = SmtResource.bounded_structure_with_inspector
                inspect SmtResource.max_bitblast_term_nodes term
          in if #complete scan then () else
            raise Feedback.mk_HOL_ERR "CPC_ProofReplay"
              "instantiate_cpc_fp_unbound_markers"
              "private FP marker scan exceeded the DAG resource limit"
          end
      val _ = List.app collect terms
    in HOLset.listItems (!variables) end

  fun with_cpc_fp_private_source_terms terms action input =
    let
      val saved = !(cpc_fp_private_source_avoid ())
      val saved_free = !(cpc_source_free_variables ())
      val cached = ref NONE
      fun avoid () =
        case !cached of
          SOME variables => variables
        | NONE =>
            let
              val variables = cpc_fp_private_source_vars terms @ saved ()
              val _ = cached := SOME variables
            in variables end
      fun run input =
        (cpc_fp_private_source_avoid () := avoid;
         cpc_source_free_variables () := Susp.delay (fn () =>
           SmtReplayImport.FVL_dag terms (Susp.force saved_free));
         action input)
    in
      Portable.finally
        (fn () => (cpc_fp_private_source_avoid () := saved;
                   cpc_source_free_variables () := saved_free)) run input
    end

  fun fresh_cpc_fp_private_marker ty =
    let
      (* Original variables come from the permitted Source scope; parsed
         declarations and earlier private allocations are reserved directly.
         Do not rescan a constructed witness operand (possibly an opaque
         binder) just to rediscover those names. *)
      val sources = (!(cpc_fp_private_source_avoid ())) ()
      (* Source scopes memoize this exact variable list. Retain it once,
         not once per marker (which would grow avoids quadratically). *)
      val _ =
        if Portable.pointer_eq (sources,!(cpc_reserved_source_scope ())) then
          ()
        else List.app reserve_cpc_name sources
      val _ = cpc_reserved_source_scope () := sources
      val marker = cpc_variant (Term.genvar ty)
      val _ = reserve_cpc_name marker
      val _ = cpc_fp_private_allocated () :=
        HOLset.add (!(cpc_fp_private_allocated ()), marker)
    in marker end

  (* CPC prints rational literals as atoms (for example `-1` and `4/3`),
     while SMT-LIB normally uses constructor syntax.  These occur in proof
     arguments and definitions even when the source query contained no
     rational atom.  Keep the compatibility layer narrow: standard literals
     remain delegated to the ordinary dictionaries and unknown proof tokens
     still fail loudly. *)
  fun cpc_literal_parsefn token indices args =
    if not (List.null indices) orelse not (List.null args) then
      SmtLib_Theories.decline "<cpc_literal_parsefn>"
        "not a nullary CPC literal"
    else case SmtLib_Parser.proof_string_token token of
      SOME value =>
        (SmtLib_String_Literal.mk_string_term value
         handle SmtLib_String_Literal.InvalidStringLiteral detail =>
           raise ERR "cpc_literal_parsefn" detail)
    | NONE =>
    if String.isPrefix "-" token orelse String.isSubstring "/" token then
      let
        val is_fraction = String.isSubstring "/" token
        val fields = String.fields (fn c => c = #"/") token
        val (numerator_text, denominator_text) =
          case fields of
            [numerator, denominator] => (numerator, denominator)
          | [numerator] => (numerator, "1")
          | _ => raise ERR "cpc_literal_parsefn" "malformed CPC rational literal"
        val numerator = Arbint.fromString numerator_text
        val denominator = Arbint.fromString denominator_text
      in
        if not is_fraction then intSyntax.term_of_int numerator
        else if denominator = Arbint.one then realSyntax.term_of_int numerator
        else realSyntax.mk_div (realSyntax.term_of_int numerator,
          realSyntax.term_of_int denominator)
      end
    else SmtLib_Theories.decline "<cpc_literal_parsefn>"
      "not a CPC rational literal"

  (* The value of a numeral, or of an [Int] or [Real] literal, that is not
     negative. *)
  fun cpc_natural_literal tm =
    let
      fun natural value =
        if Arbint.< (value, Arbint.zero) then NONE
        else SOME (Arbint.toNat value)
    in
      if numSyntax.is_numeral tm then SOME (numSyntax.dest_numeral tm)
      else if intSyntax.is_int_literal tm then
        natural (intSyntax.int_of_term tm)
      else if realSyntax.is_real_literal tm then
        natural (realSyntax.int_of_term tm)
      else NONE
    end

  fun numeral_of_term where_ tm =
    case cpc_natural_literal tm of
      SOME n => n
    | NONE => raise ERR where_
        ("expected a CPC natural-number argument: " ^
         Hol_pp.term_to_string tm)

  (* A width in [(@bv n w)] is a closed integer expression. *)
  fun cpc_bv_width width =
    case cpc_natural_literal width of
      SOME n => n
    | NONE => numeral_of_term "@bv width" (boolSyntax.rhs (Thm.concl
        (Conv.QCONV intLib.REDUCE_CONV width)))

  (* [(@bv n w)]: a word literal for a literal [n >= 0], otherwise [i2w n],
     as for [int_to_bv]. *)
  fun cpc_mk_bv (value, width) =
    let
      val width = cpc_bv_width width
    in
      case cpc_natural_literal value of
        SOME n => wordsSyntax.mk_word (n, width)
      | NONE => integer_wordSyntax.mk_i2w
          (value, fcpSyntax.mk_numeric_type width)
    end

  val cpc_bit_one = wordsSyntax.mk_word (Arbnum.one, Arbnum.one)
  val cpc_bit_zero = wordsSyntax.mk_word (Arbnum.zero, Arbnum.one)

  (* The one-bit word that is set iff [condition] holds. *)
  fun cpc_mk_bit condition =
    boolSyntax.mk_cond (condition, cpc_bit_one, cpc_bit_zero)

  (* These compact constructors are emitted by cvc5's CPC printer, not by
     SMT-LIB source files.  They are definitional presentations of ordinary
     HOL bit-vector terms. *)
  fun cpc_bv_parsefn token indices args =
    if not (List.null indices) then
      SmtLib_Theories.decline "<cpc_bv_parsefn>"
        "unexpected indexed CPC bit-vector term"
    else
      case (token, args) of
        ("@bv", [value, width]) => cpc_mk_bv (value, width)
      | ("@bvsize", [word]) =>
          intSyntax.mk_injected
            (numSyntax.mk_numeral
              (fcpLib.index_to_num (wordsSyntax.dim_of word)))
      | ("@bit", [index, word]) =>
          wordsSyntax.mk_word_bit
            (numSyntax.mk_numeral (numeral_of_term "@bit index" index), word)
      | ("@from_bools", bits) => SmtLib_Theories.mk_bbterm bits
      | ("bvsltbv", [left, right]) =>
          cpc_mk_bit (wordsSyntax.mk_word_lt (left, right))
      | ("bvultbv", [left, right]) =>
          cpc_mk_bit (wordsSyntax.mk_word_lo (left, right))
      | ("bvredand", [word]) =>
          cpc_mk_bit (boolSyntax.mk_eq
            (word, wordsSyntax.mk_word_T (wordsSyntax.dim_of word)))
      | ("bvredor", [word]) =>
          boolSyntax.mk_cond
            (boolSyntax.mk_eq
               (word, wordsSyntax.mk_n2w
                  (numSyntax.zero_tm, wordsSyntax.dim_of word)),
             cpc_bit_zero, cpc_bit_one)
      | ("concat", first :: rest) =>
          List.foldl
            (fn (right, left) => wordsSyntax.mk_word_concat (left, right))
            first rest
      | _ => SmtLib_Theories.decline "<cpc_bv_parsefn>"
          "malformed CPC bit-vector term"

  val smt_int_log2_tm = Term.prim_mk_const
    {Thy = "HolSmt", Name = "smt_int_log2"}
  val smt_int_ispow2_tm = Term.prim_mk_const
    {Thy = "HolSmt", Name = "smt_int_ispow2"}

  (* cvc5's [int.pow2] is 0 at a negative argument, where [Num] would give
     its absolute value.  A literal argument selects its branch here. *)
  fun cpc_mk_pow2 exponent =
    let
      val zero = intSyntax.zero_tm
      val power = intSyntax.mk_exp
        (intSyntax.term_of_int (Arbint.fromInt 2),
         intSyntax.mk_Num exponent)
    in
      if intSyntax.is_int_literal exponent then
        if Arbint.< (intSyntax.int_of_term exponent, Arbint.zero) then zero
        else power
      else
        boolSyntax.mk_cond (intSyntax.mk_less (exponent, zero), zero, power)
    end

  (* A linear-integer source proof can introduce real-valued rational
     coefficients.  cvc5 writes the corresponding floor/coercion operators
     even though the input logic did not need the mixed Int/Real dictionary. *)
  fun cpc_intreal_parsefn token indices args =
    if not (List.null indices) then
      SmtLib_Theories.decline "<cpc_intreal_parsefn>"
        "unexpected indexed CPC arithmetic term"
    else
      case (token, args) of
        ("to_int", [real]) => intrealSyntax.mk_INT_FLOOR real
      | ("to_real", [integer]) => intrealSyntax.mk_real_of_int integer
      | ("int.pow2", [exponent]) => cpc_mk_pow2 exponent
      | ("int.log2", [integer]) => Term.mk_comb (smt_int_log2_tm, integer)
      | ("int.ispow2", [integer]) =>
          Term.mk_comb (smt_int_ispow2_tm, integer)
      (* Integer [abs] is the SMT-LIB entry. *)
      | ("abs", [real]) =>
          if Type.compare (Term.type_of real, realSyntax.real_ty) = EQUAL
          then realSyntax.mk_absval real
          else SmtLib_Theories.decline "<cpc_intreal_parsefn>"
            "not a real argument"
      | _ => SmtLib_Theories.decline "<cpc_intreal_parsefn>"
          "malformed CPC arithmetic term"

  (* CPC prints every indexed SMT-LIB term identifier as an ordinary
     application whose leading arguments are the indices.  Derive the
     adapter from the authoritative ALL-logic registry, retaining the
     official SMT-LIB entries and cvc5's proof-term extensions (but not
     another solver's dialect).  This covers the current 23 entries,
     including duplicate overloaded entries, and makes a future applicable
     registry addition available without another CPC list. *)
  fun distinct_metadata (metadata : SmtLib_Theories.symbol_metadata list) =
    List.rev (List.foldl (fn (entry, acc) => Lib.insert entry acc) [] metadata)

  val cpc_indexed_term_registry = distinct_metadata (List.filter
    (fn ({kind, source, attributes, ...}
          : SmtLib_Theories.symbol_metadata) =>
      kind = "term" andalso #indexed attributes andalso
      (case source of
         SmtLib_Theories.Official => true
       | SmtLib_Theories.Extension "cvc5" => true
       | SmtLib_Theories.Extension _ => false))
    (SmtLib_Logics.metadata_of_logic "ALL"))

  fun indexed_family_arities metadata =
    let
      fun add ({name, attributes, ...}: SmtLib_Theories.symbol_metadata,
          families) =
        let
          val arity = List.length (#parametric_sorts attributes)
        in
          case Redblackmap.peek (families, name) of
            NONE => Redblackmap.insert (families, name, arity)
          | SOME old_arity =>
              if old_arity = arity then families
              else raise ERR "indexed_family_arities"
                ("inconsistent indexed arities for registry symbol " ^ name)
        end
    in
      Redblackmap.listItems (List.foldl add
        (Redblackmap.mkDict String.compare) metadata)
    end

  val cpc_indexed_term_families =
    indexed_family_arities cpc_indexed_term_registry

  fun cpc_deindexed_parsefn source_dict source_name index_arity token
      indices args =
    if source_name = "_" andalso token <> "_" then
      SmtLib_Theories.decline "<cpc_deindexed_parsefn>"
        "generic indexed adapter does not match this token"
    else if not (List.null indices) then
      SmtLib_Parser.apply_term source_dict source_name indices args
    else if List.length args < index_arity then
      SmtLib_Theories.decline "<cpc_deindexed_parsefn>"
        (token ^ " expects " ^ Int.toString index_arity ^
         " flattened index argument(s)")
    else
      SmtLib_Parser.apply_term source_dict source_name
        (List.take (args, index_arity)) (List.drop (args, index_arity))

  fun with_cpc_deindexed_entries tmdict =
    List.foldl
      (fn ((name, arity), dict) =>
        if Option.isSome (Redblackmap.peek (tmdict, name)) then
          let
            val adapter = cpc_deindexed_parsefn tmdict name arity
            (* [_] is also the parser's generic literal pseudo-entry.  Its
               non-indexed alternatives must remain available for atoms such
               as [#b0]; every real indexed family is replaced outright so
               malformed flattened applications cannot fall through. *)
            val entries = if name = "_" then
                adapter :: Redblackmap.find (tmdict, name)
              else [adapter]
          in
            Redblackmap.insert (dict, name, entries)
          end
        else dict)
      tmdict cpc_indexed_term_families

  (* [to_fp_bv] is a genuinely CPC-specific alias, rather than an indexed
     SMT-LIB registry name. *)
  fun cpc_to_fp_bv_parsefn token indices args =
    case (token, indices, args) of
      ("to_fp_bv", [_, _], _) =>
        SmtLib_Theories.FloatingPoint.to_fp indices args
    | ("to_fp_bv", [], eb :: sb :: rest) =>
        SmtLib_Theories.FloatingPoint.to_fp [eb, sb] rest
    | _ => raise ERR "cpc_to_fp_bv_parsefn"
        "to_fp_bv expects two FP format indices"

  type cpc_fp_private_binding = {
    marker : Term.term,
    kind : string,
    source : Term.term
  }

  val cpc_fp_private_bindings_ref =
    parse_table (fn () => ([] : cpc_fp_private_binding list))

  val cpc_fp_private_buckets =
    parse_table (fn () =>
      (NONE : (int, cpc_fp_private_binding list) Redblackmap.dict option))

  val cpc_fp_private_unbound_markers_ref =
    parse_table (fn () => ([] : (Term.term * string) list))

  (* Markers are variables. Compare shared type annotations with a
     short-lived memo so the index never retains a lookup's types. *)
  fun private_identity_compare (left,right) =
    if Portable.pointer_eq (left,right) then EQUAL else
    let val (ln,lt) = Term.dest_var left
        val (rn,rt) = Term.dest_var right
    in
      case String.compare (ln,rn) of
        EQUAL => SmtReplayTermBridge.new_type_order () (lt,rt)
      | order => order
    end

  fun empty_private_identity_index () = HOLset.empty private_identity_compare
  val cpc_fp_private_identity_index =
    parse_table empty_private_identity_index
  fun register_cpc_fp_private_identity marker =
    cpc_fp_private_identity_index () := HOLset.add
      (!(cpc_fp_private_identity_index ()),marker)
  fun is_cpc_fp_private_marker term =
    Term.is_var term andalso HOLset.member
      (!(cpc_fp_private_identity_index ()),term)
  fun cpc_fp_private_markers_registered () =
    not (HOLset.isEmpty (!(cpc_fp_private_identity_index ())))

  fun cpc_fp_private_bindings () = !(cpc_fp_private_bindings_ref ())
  fun cpc_fp_private_unbound_markers () =
    !(cpc_fp_private_unbound_markers_ref ())

  fun cpc_fp_private_abbreviation token sort_marker source =
    let
      val ty = Term.type_of sort_marker
      (* The bounded hash ignores binder bodies. Alpha conversion still
         decides whether two sources in a bucket denote the same marker. *)
      val bucket = Option.map (fn table => (table, term_intern_hash source))
        (!(cpc_fp_private_buckets ()))
      val candidates = case bucket of
          SOME (table, index) =>
            Option.getOpt (Redblackmap.peek (table, index), [])
        | NONE => !(cpc_fp_private_bindings_ref ())
      fun same ({marker, kind, source = saved} : cpc_fp_private_binding) =
        kind = token andalso
        Type.compare (Term.type_of marker, ty) = EQUAL
        andalso (Portable.pointer_eq (saved, source) orelse
                 Term.aconv saved source)
    in
      case List.find same candidates of
        SOME {marker, ...} => marker
      | NONE =>
          let
            val marker = fresh_cpc_fp_private_marker ty
            val binding = {marker = marker, kind = token, source = source}
          in
            cpc_fp_private_bindings_ref () :=
              binding :: !(cpc_fp_private_bindings_ref ());
            Option.app (fn (table, index) =>
              cpc_fp_private_buckets () := SOME
                (Redblackmap.insert (table, index, binding :: candidates)))
              bucket;
            register_cpc_fp_private_identity marker;
            marker
          end
    end

  fun cpc_fp_private_parsefn token indices args =
    if not (List.null indices) then
      raise ERR "cpc_fp_private_parsefn" "unexpected indices"
    else
      case args of
        [sort_marker] =>
          let
            val marker = fresh_cpc_fp_private_marker (Term.type_of sort_marker)
          in
            cpc_fp_private_unbound_markers_ref () :=
              (marker, token) :: !(cpc_fp_private_unbound_markers_ref ());
            register_cpc_fp_private_identity marker;
            marker
          end
      | [sort_marker, source] =>
          cpc_fp_private_abbreviation token sort_marker source
      | _ => raise ERR "cpc_fp_private_parsefn"
          (token ^ " expects a sort marker and at most one " ^
           "floating-point operand")

  fun cpc_fp_rounding_parsefn token indices args =
    if token <> "@fp.RMBITBLAST" orelse not (List.null indices) then
      raise ERR "cpc_fp_rounding_parsefn"
        "malformed private rounding-mode bit-blast"
    else
      case args of
        [source] =>
          let
            val constant = Term.prim_mk_const
              {Thy = "smtfloatReplayWord",
               Name = "smtfp_cvc_rounding_bits"}
            val (domain, _) = Type.dom_rng (Term.type_of constant)
            val instantiation =
              Type.match_type domain (Term.type_of source)
          in Term.mk_comb (Term.inst instantiation constant, source) end
      | _ => raise ERR "cpc_fp_rounding_parsefn"
          "private rounding-mode bit-blast expects one operand"

  fun cpc_private_const_parsefn token indices args =
    if token <> "@const" orelse not (List.null indices) then
      raise ERR "cpc_private_const_parsefn" "malformed private constant"
    else
      case args of
        [index, sort_marker] =>
          let
            val _ =
              Type.compare (Term.type_of index, intSyntax.int_ty) = EQUAL
              orelse raise ERR "cpc_private_const_parsefn"
                "@const index must have HOL int type"
          in
            Term.mk_var
              ("@cpc.const." ^
               Arbnum.toString (numeral_of_term token index),
               Term.type_of sort_marker)
          end
      | _ => raise ERR "cpc_private_const_parsefn"
          "@const expects an index and a sort marker"

  fun cpc_bvite_parsefn token indices args =
    if token <> "bvite" orelse not (List.null indices) then
      raise ERR "cpc_bvite_parsefn" "malformed bvite"
    else
      case args of
        [condition, then_branch, else_branch] =>
          boolSyntax.mk_cond
            (wordsSyntax.mk_word_bit (numSyntax.zero_tm, condition),
             then_branch, else_branch)
      | _ => raise ERR "cpc_bvite_parsefn" "bvite expects three arguments"

  (* Totalized FP operators are private bit-blaster vocabulary.  Keep each
     application as an uninterpreted HOL function: its defining `trust` step
     is accepted only if the FP re-prover can establish the relationship to
     the public SMT-LIB operator. *)
  fun cpc_fp_total_parsefn token indices args =
    if not (List.null indices) orelse List.null args then
      raise ERR "cpc_fp_total_parsefn" "malformed private FP operator"
    else
      let
        val result_type = Term.type_of (List.hd args)
        val function_type = boolSyntax.list_mk_fun
          (List.map Term.type_of args, result_type)
      in
        Term.list_mk_comb (Term.mk_var (token, function_type), args)
      end

  (* cvc5's CPC signature contains totalized arithmetic operators that are
     not SMT-LIB symbols.  Integer totals have specified zero branches;
     integer by-zero skolems remain HOL's underspecified ediv/emod at zero.
     Real by-zero uses smt_rdiv, since HOL real division is specified there. *)
  val smt_ediv_total_tm = Term.prim_mk_const
    {Thy = "HolSmt", Name = "smt_ediv_total"}
  val smt_emod_total_tm = Term.prim_mk_const
    {Thy = "HolSmt", Name = "smt_emod_total"}
  val smt_rdiv_tm = Term.prim_mk_const
    {Thy = "HolSmt", Name = "smt_rdiv"}

  fun cpc_arith_total_error message =
    raise ERR "cpc_arith_total_parsefn" message

  fun cpc_left_assoc name constructor args =
    case args of
      first :: rest =>
        if List.null rest then
          cpc_arith_total_error (name ^ " expects at least two arguments")
        else List.foldl (fn (right, left) => constructor (left, right))
          first rest
    | [] => cpc_arith_total_error (name ^ " expects arguments")

  fun cpc_real_arg arg =
    if Type.compare (Term.type_of arg, intSyntax.int_ty) = EQUAL then
      intrealSyntax.mk_real_of_int arg
    else arg

  fun cpc_arith_total_parsefn token indices args =
    if not (List.null indices) then
      cpc_arith_total_error (token ^ " does not accept indices")
    else
      case token of
        "div_total" => cpc_left_assoc token
          (fn (left, right) => Term.list_mk_comb
            (smt_ediv_total_tm, [left, right])) args
      | "mod_total" =>
          (case args of
             [left, right] => Term.list_mk_comb
               (smt_emod_total_tm, [left, right])
           | _ => cpc_arith_total_error "mod_total expects two arguments")
      | "/_total" => cpc_left_assoc token
          (fn (left, right) => realSyntax.mk_div (left, right))
          (List.map cpc_real_arg args)
      | "@int_div_by_zero" =>
          (case args of
             [arg] => SmtLib_Theories.mk_int_ediv
               (arg, intSyntax.zero_tm)
           | [] => Term.mk_var (token, intSyntax.int_ty)
           | _ => cpc_arith_total_error
               "@int_div_by_zero expects one argument")
      | "@mod_by_zero" =>
          (case args of
             [arg] => SmtLib_Theories.mk_int_emod
               (arg, intSyntax.zero_tm)
           | [] => Term.mk_var (token, intSyntax.int_ty)
           | _ => cpc_arith_total_error
               "@mod_by_zero expects one argument")
      | "@div_by_zero" =>
          (case args of
             [arg] => Term.list_mk_comb
               (smt_rdiv_tm, [arg, realSyntax.zero_tm])
           | [] => Term.mk_var (token, realSyntax.real_ty)
           | _ => cpc_arith_total_error
               "@div_by_zero expects one argument")
      | _ => cpc_arith_total_error
        ("unsupported totalized arithmetic symbol " ^ token)

  (* [^], [**] and [**_total] whose exponent is closed and has a natural
     number as its value.  cvc5 writes such an exponent as it was given.  A
     division by zero has no value. *)
  fun cpc_exponent_value exponent =
    case cpc_natural_literal exponent of
      NONE =>
        if List.null (Term.free_vars exponent) then
          cpc_natural_literal (boolSyntax.rhs (Thm.concl
            (simpLib.SIMP_CONV (bossLib.srw_ss ())
              [HolSmtTheory.smt_rdiv_eq_div, integerTheory.EDIV_DEF,
               integerTheory.EMOD_DEF, HolSmtTheory.smt_ediv_total_compute,
               HolSmtTheory.smt_emod_total_compute] exponent)))
          handle Conv.UNCHANGED => NONE
        else NONE
    | value => value

  fun cpc_pow_parsefn token indices args =
    case (indices, args) of
      ([], [base, exponent]) =>
        (case Option.map numSyntax.mk_numeral
                (cpc_exponent_value exponent) of
           SOME n =>
             if Type.compare (Term.type_of base, intSyntax.int_ty) = EQUAL
             then intSyntax.mk_exp (base, n)
             else realSyntax.mk_pow (base, n)
         | NONE => raise ERR "cpc_pow_parsefn"
             (token ^ ": the exponent is not a non-negative constant: " ^
              Hol_pp.term_to_string exponent))
    | _ => raise ERR "cpc_pow_parsefn" (token ^ " expects two arguments")

  (* [(@indexed_root_predicate k (x ~ 0) p)]: [x] stands in the relation to
     the k-th root of [p], taken as a polynomial in [x]. *)
  val smt_real_root_tm = Term.prim_mk_const
    {Thy = "HolSmt", Name = "smt_real_root"}
  fun cpc_root_predicate_parsefn token indices args =
    case (indices, args) of
      ([], [index, relation, polynomial]) =>
        let
          fun fail problem tm = raise ERR "cpc_root_predicate_parsefn"
            (token ^ ": " ^ problem ^ ": " ^ Hol_pp.term_to_string tm)
          val (operator, x) =
            let val (applied, _) = Term.dest_comb relation
            in Term.dest_comb applied end
            handle Feedback.HOL_ERR _ => fail "not a binary relation" relation
          fun require_real tm =
            if Type.compare (Term.type_of tm, realSyntax.real_ty) = EQUAL
            then ()
            else fail "not a real term" tm
          val _ = List.app require_real [x, polynomial]
          val k = case cpc_natural_literal index of
              SOME k => numSyntax.mk_numeral k
            | NONE => raise ERR "cpc_root_predicate_parsefn"
                (token ^ ": the root index is not a numeral")
          val bound = Term.variant (Term.free_vars polynomial)
            (Term.mk_var ("x", Term.type_of x))
          val body = Term.subst [{redex = x, residue = bound}] polynomial
          val root = Term.list_mk_comb (smt_real_root_tm,
            [k, Term.mk_abs (bound, body)])
        in
          Term.list_mk_comb (operator, [x, root])
        end
    | _ => raise ERR "cpc_root_predicate_parsefn"
        (token ^ " expects three arguments")

  (* String and regular-language operators, left-associated. *)
  fun cpc_concat_parsefn theory_name token indices args =
    if not (List.null indices) then
      raise ERR "cpc_concat_parsefn" "unexpected concat indices"
    else
      let
        val constant =
          Term.prim_mk_const {Thy = "smtstring", Name = theory_name}
        fun concat (right, left) =
          Term.list_mk_comb (constant, [left, right])
      in
        case args of
          first :: rest => List.foldl concat first rest
        | [] => raise ERR "cpc_concat_parsefn"
            (token ^ " expects at least one CPC argument")
      end

  fun with_cpc_fp_entries tmdict =
    let
      val tmdict = List.foldl
        (fn (name, dict) => Library.extend_dict
          ((name, cpc_fp_private_parsefn), dict))
        tmdict cpc_fp_private_names
      val tmdict = Library.extend_dict
        (("@fp.RMBITBLAST", cpc_fp_rounding_parsefn), tmdict)
      val tmdict = Library.extend_dict
        (("bvite", cpc_bvite_parsefn), tmdict)
      val tmdict = List.foldl
        (fn (name, dict) => Library.extend_dict
          ((name, cpc_fp_total_parsefn), dict))
        tmdict ["fp.max_total", "fp.min_total"]
    in
      Library.extend_dict
        (("to_fp_bv", cpc_to_fp_bv_parsefn), tmdict)
    end

  val cpc_smtstr_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "smtstr", Args = []}

  fun cpc_skolem_error where_ message = raise ERR where_ message

  (* Parameterized CPC skolems are authoritative typed symbols, not an
     invitation to synthesize a fresh UF at whatever types happen to parse.
     Keep all sort/coherence checks in this fail-closed boundary. *)
  val cpc_reglan_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "reglan", Args = []}

  fun cpc_type_eq (left, right) = Type.compare (left, right) = EQUAL

  fun cpc_expect_type where_ expected term =
    if cpc_type_eq (Term.type_of term, expected) then ()
    else cpc_skolem_error where_ "parameterized-skolem sort mismatch"

  fun cpc_expect_same where_ left right =
    if cpc_type_eq (Term.type_of left, Term.type_of right) then ()
    else cpc_skolem_error where_
      "parameterized-skolem arguments have different sorts"

  fun cpc_expect_smtstr where_ term =
    cpc_expect_type where_ cpc_smtstr_ty term

  fun cpc_expect_reglan where_ term =
    cpc_expect_type where_ cpc_reglan_ty term

  fun cpc_reglan_equiv left right =
    SmtRegLanProve.mk_equiv (left, right)

  (* RegLan is an extensional sort in SMT-LIB and cvc5's CPC calculus.  This
     dictionary is proof-local: source HOL equality remains constructor
     equality and is rejected by translation below. *)
  fun cpc_equality_parsefn token indices args =
    let
      val _ = List.null indices orelse cpc_skolem_error
        "cpc_equality_parsefn" "equality does not accept indices"
      val _ = List.length args >= 2 orelse cpc_skolem_error
        "cpc_equality_parsefn" "equality expects at least two arguments"
      val ty = Term.type_of (List.hd args)
      val _ = List.all (fn arg => cpc_type_eq (Term.type_of arg, ty)) args
        orelse cpc_skolem_error "cpc_equality_parsefn"
          "equality arguments have different sorts"
      fun adjacent relation (left :: right :: rest) =
            relation left right :: adjacent relation (right :: rest)
        | adjacent _ _ = []
      val relation =
        if cpc_type_eq (ty, cpc_reglan_ty) then cpc_reglan_equiv
        else fn left => fn right => boolSyntax.mk_eq (left, right)
    in
      boolSyntax.list_mk_conj (adjacent relation args)
    end

  fun cpc_distinct_parsefn token indices args =
    let
      val _ = List.null indices orelse cpc_skolem_error
        "cpc_distinct_parsefn" "distinct does not accept indices"
      val _ = List.length args >= 2 orelse cpc_skolem_error
        "cpc_distinct_parsefn" "distinct expects at least two arguments"
      val ty = Term.type_of (List.hd args)
      val _ = List.all (fn arg => cpc_type_eq (Term.type_of arg, ty)) args
        orelse cpc_skolem_error "cpc_distinct_parsefn"
          "distinct arguments have different sorts"
      fun pairs _ [] = []
        | pairs relation (left :: rest) =
            List.map (fn right => boolSyntax.mk_neg (relation left right))
              rest @ pairs relation rest
    in
      if cpc_type_eq (ty, cpc_reglan_ty) then
        boolSyntax.list_mk_conj (pairs cpc_reglan_equiv args)
      else
        listSyntax.mk_all_distinct (listSyntax.mk_list (args, ty))
    end

  fun cpc_expect_int where_ term =
    cpc_expect_type where_ intSyntax.int_ty term

  fun cpc_sequence_element where_ term =
    if cpc_type_eq (Term.type_of term, cpc_smtstr_ty) then numSyntax.num
    else
      (listSyntax.dest_list_type (Term.type_of term)
       handle Feedback.HOL_ERR _ => cpc_skolem_error where_
         "expected a String or Seq argument")

  fun cpc_expect_same_sequence where_ left right =
    let
      val left_element = cpc_sequence_element where_ left
      val right_element = cpc_sequence_element where_ right
    in
      if cpc_type_eq (left_element, right_element) andalso
         cpc_type_eq (Term.type_of left, Term.type_of right) then ()
      else cpc_skolem_error where_
        "parameterized-skolem expected same-element Seq arguments"
    end

  fun cpc_function_types where_ function =
    Type.dom_rng (Term.type_of function)
    handle Feedback.HOL_ERR _ => cpc_skolem_error where_
      "expected a function argument"

  fun cpc_expect_function where_ domain range function =
    let val (actual_domain, actual_range) =
      cpc_function_types where_ function
    in
      if cpc_type_eq (domain, actual_domain) andalso
         cpc_type_eq (range, actual_range) then ()
      else cpc_skolem_error where_
        "parameterized-skolem function domain/range mismatch"
    end

  fun cpc_opaque_skolem token result_ty args =
    Term.list_mk_comb
      (Term.mk_var (token,
        boolSyntax.list_mk_fun (List.map Term.type_of args, result_ty)), args)

  fun cpc_purify_parsefn token indices args =
    case (token, indices, args) of
      ("@purify", [], [term]) => term
    | _ => cpc_skolem_error "cpc_purify_parsefn"
        "malformed @purify application"

  (* @name. ~(left name = right name), the witness of a function
     disequality.  Substituting the operands into a small template keeps
     them shared: binding the variable in the built body (mk_abs) would copy
     them. *)
  fun cpc_deq_diff name left right =
    let
      val function_type = Term.type_of left
      val variable = Term.mk_var (name, #1 (Type.dom_rng function_type))
      val f = Term.genvar function_type
      val g = Term.genvar function_type
    in
      Term.subst [{redex = f, residue = left}, {redex = g, residue = right}]
        (boolSyntax.mk_select (variable, boolSyntax.mk_neg
          (boolSyntax.mk_eq (Term.mk_comb (f, variable),
            Term.mk_comb (g, variable)))))
    end

  fun cpc_array_deq_diff_parsefn token indices args =
    case (token, indices, args) of
      ("@array_deq_diff", [], [left, right]) =>
        let
          val _ = cpc_function_types token left
          val _ = cpc_expect_same token left right
        in cpc_deq_diff "array_deq_diff_x" left right end
    | _ => cpc_skolem_error "cpc_array_deq_diff_parsefn"
        "malformed @array_deq_diff application"

  fun immediate_forall_block quantified =
    let
      val exact =
        Option.map (List.length o #variables) (open_binder quantified)
    in List.hd (cpc_skolem_block_sizes exact quantified) end

  fun cpc_quantifiers_skolemize_parsefn token indices args =
    case (token, indices, args) of
      ("@quantifiers_skolemize", [], [quantified, index_term]) =>
        let
          val where_ = "cpc_quantifiers_skolemize_parsefn"
          val _ = cpc_expect_int token index_term
          val index =
            (intSyntax.int_of_term index_term
             handle Feedback.HOL_ERR _ => cpc_skolem_error where_
               "expected a concrete integer binder index")
          val _ = if Arbint.< (index, Arbint.zero) then
              cpc_skolem_error where_ "binder index is negative"
            else ()
          val _ = if boolSyntax.is_forall quantified then ()
            else cpc_skolem_error where_
              "expected a FORALL Boolean formula"
          val immediate_count = immediate_forall_block quantified
          val {witnesses, ...} = cpc_skolemization immediate_count quantified
          fun witness_at _ [] = cpc_skolem_error where_
                "binder index is outside the quantified formula"
            | witness_at current (witness :: rest) =
                (case Arbint.compare (index, current) of
                   EQUAL => witness
                 | GREATER =>
                     witness_at (Arbint.+ (current, Arbint.one)) rest
                 | LESS => cpc_skolem_error where_
                     "binder index is outside the quantified formula")
        in
          witness_at Arbint.zero witnesses
        end
    | _ => cpc_skolem_error "cpc_quantifiers_skolemize_parsefn"
        "malformed @quantifiers_skolemize application"

  fun cpc_sets_deq_diff_parsefn token indices args =
    case (token, indices, args) of
      ("@sets_deq_diff", [], [left, right]) =>
        let
          val (_, range) = cpc_function_types token left
          val _ = cpc_expect_type token Type.bool
            (Term.mk_var ("set_range", range))
          val _ = cpc_expect_same token left right
        in cpc_deq_diff "sets_deq_diff_x" left right end
    | _ => cpc_skolem_error "cpc_sets_deq_diff_parsefn"
        "malformed @sets_deq_diff application"

  fun cpc_bag_element where_ bag =
    let val (element, count) =
      (Type.dom_rng (Term.type_of bag)
       handle Feedback.HOL_ERR _ => cpc_skolem_error where_
         "parameterized-skolem expected a Bag argument")
    in
      if Type.compare (count, numSyntax.num) = EQUAL then element
      else cpc_skolem_error where_
        "parameterized-skolem expected a Bag argument"
    end

  fun cpc_bag_element_type where_ bag_ty =
    let val (element, count) =
      (Type.dom_rng bag_ty
       handle Feedback.HOL_ERR _ => cpc_skolem_error where_
         "parameterized-skolem expected a nested Bag argument")
    in
      if cpc_type_eq (count, numSyntax.num) then element
      else cpc_skolem_error where_
        "parameterized-skolem expected a nested Bag argument"
    end

  fun cpc_bag_skolem_parsefn token indices args =
    if not (List.null indices) then
      cpc_skolem_error "cpc_bag_skolem_parsefn"
        (token ^ " does not accept indices")
    else
      case (token, args) of
        ("@bags_deq_diff", [left, right]) =>
          let
            val _ = cpc_bag_element token left
            val _ =
              if Type.compare (Term.type_of left, Term.type_of right) = EQUAL
              then ()
              else cpc_skolem_error token
                "expected two Bags of the same type"
          in cpc_deq_diff "bags_deq_diff_x" left right end
      | ("@tables_group_part", [table]) =>
          let
            val bag_ty = cpc_bag_element token table
            val element = cpc_bag_element_type token bag_ty
          in
            cpc_opaque_skolem token (Type.--> (element, bag_ty)) args
          end
      | ("@tables_group_part_element", [table, bag]) =>
          let
            val nested_bag_ty = cpc_bag_element token table
            val element = cpc_bag_element_type token nested_bag_ty
            val _ = cpc_expect_type token nested_bag_ty bag
          in
            cpc_opaque_skolem token element args
          end
      | ("@bags_map_sum", [function, bag, image]) =>
          let
            val element = cpc_bag_element token bag
            val (domain, range) = cpc_function_types token function
            val _ = cpc_type_eq (domain, element) orelse
              cpc_skolem_error token
                ("parameterized-skolem Bag-map function domain does not " ^
                 "match Bag element")
            val _ = cpc_expect_type token range image
          in
            cpc_opaque_skolem token
              (Type.--> (intSyntax.int_ty, intSyntax.int_ty)) args
          end
      | ("@bags_distinct_elements", [bag]) =>
          cpc_opaque_skolem token (Type.--> (intSyntax.int_ty,
            cpc_bag_element token bag)) args
      | ("@bags_distinct_elements_size", [bag]) =>
          (ignore (cpc_bag_element token bag);
           cpc_opaque_skolem token intSyntax.int_ty args)
      | ("@bags_map_preimage_injective", [function, bag, image]) =>
          let
            val element = cpc_bag_element token bag
            val (_, range) = cpc_function_types token function
            val _ = cpc_expect_function token element range function
            val _ = cpc_expect_type token range image
          in
            cpc_opaque_skolem token element args
          end
      | _ => cpc_skolem_error "cpc_bag_skolem_parsefn"
          ("malformed parameterized Bag skolem " ^ token)

  fun cpc_same_const thy name tm =
    case Lib.total Term.dest_thy_const tm of
      SOME {Thy, Name, ...} => Thy = thy andalso Name = name
    | NONE => false

  fun cpc_regex_concat_pair regex =
    case boolSyntax.strip_comb regex of
      (head, [left, right]) =>
        if cpc_same_const "smtstring" "reglan_concat" head then
          SOME (left, right)
        else NONE
    | _ => NONE

  fun cpc_strip_regex_concat regex =
    let
      fun collect [] components = List.rev components
        | collect (term :: pending) components =
            case cpc_regex_concat_pair term of
              SOME (left, right) =>
                collect (left :: right :: pending) components
            | NONE => collect pending (term :: components)
    in
      collect [regex] []
    end

  fun cpc_re_unfold_pos_direct_star regex =
    let
      fun recognized body middle suffix =
        case boolSyntax.strip_comb middle of
          (star, [star_body]) =>
            if cpc_same_const "smtstring" "reglan_star" star andalso
               Term.aconv body star_body andalso Term.aconv body suffix
            then SOME [body, middle, suffix]
            else NONE
        | _ => NONE
      val right_associated =
        case cpc_regex_concat_pair regex of
          SOME (body, rest) =>
            (case cpc_regex_concat_pair rest of
               SOME (middle, suffix) => recognized body middle suffix
             | NONE => NONE)
        | NONE => NONE
    in
      case right_associated of
        SOME components => SOME components
      | NONE =>
          (case cpc_regex_concat_pair regex of
             SOME (front, suffix) =>
               (case cpc_regex_concat_pair front of
                  SOME (body, middle) => recognized body middle suffix
                | NONE => NONE)
           | NONE => NONE)
    end

  fun cpc_re_unfold_pos_regexps regex =
    case cpc_re_unfold_pos_direct_star regex of
      SOME components => components
    | NONE => cpc_strip_regex_concat regex

  fun cpc_re_unfold_pos_decomposition_from regexps avoids string =
    let
      val list_ty = listSyntax.mk_list_type cpc_smtstr_ty
      val pieces = Term.variant avoids
        (Term.mk_var ("re_unfold_pos_pieces", list_ty))
      fun piece position = listSyntax.mk_el
        (numSyntax.mk_numeral (Arbnum.fromInt position), pieces)
      val positions = List.tabulate (List.length regexps, Lib.I)
      val selected = List.map piece positions
      val regex_list = listSyntax.mk_list
        (regexps, Term.type_of (List.hd regexps))
      val count = listSyntax.mk_length regex_list
      val position = Term.mk_var ("i", numSyntax.num)
      fun selected_list candidate = listSyntax.mk_genlist
        (Term.mk_abs (position, listSyntax.mk_el (position, candidate)),
         count)
      val concat_list = Term.prim_mk_const
        {Thy = "smtstring", Name = "smtstr_concat_list"}
      val membership_relation = Term.prim_mk_const
        {Thy = "smtstring", Name = "smt_in_re"}
      val list_relation = Term.inst
        [{redex = Type.alpha, residue = cpc_smtstr_ty},
         {redex = Type.beta, residue = Term.type_of (List.hd regexps)}]
        (Term.prim_mk_const {Thy = "list", Name = "LIST_REL"})
      val empty = Term.mk_comb
        (Term.prim_mk_const {Thy = "smtstring", Name = "SmtStr"},
         listSyntax.mk_nil numSyntax.num)
      fun ordinary candidate = boolSyntax.list_mk_conj
        [boolSyntax.mk_eq (listSyntax.mk_length candidate, count),
         boolSyntax.mk_eq
           (string, Term.mk_comb (concat_list, selected_list candidate)),
         Term.list_mk_comb
           (list_relation,
            [membership_relation, selected_list candidate, regex_list])]
      fun endpoints candidate = boolSyntax.mk_conj
        (boolSyntax.mk_neg (boolSyntax.mk_eq
           (listSyntax.mk_el (numSyntax.zero_tm, candidate), empty)),
         boolSyntax.mk_neg (boolSyntax.mk_eq
           (listSyntax.mk_el
             (Term.mk_comb
                (Term.prim_mk_const {Thy = "prim_rec", Name = "PRE"},
                 count),
              candidate),
            empty)))
      val other = Term.variant (pieces :: avoids)
        (Term.mk_var ("re_unfold_pos_other", list_ty))
      val guarded_exists = boolSyntax.mk_exists
        (other, boolSyntax.mk_conj (ordinary other, endpoints other))
      val predicate = boolSyntax.mk_conj
        (ordinary pieces,
         boolSyntax.mk_imp (guarded_exists, endpoints pieces))
    in
      {pieces = pieces, regexps = regexps, selected = selected,
       predicate = predicate,
       witness = boolSyntax.mk_select (pieces, predicate)}
    end

  fun cpc_re_unfold_pos_decomposition string regex =
    cpc_re_unfold_pos_decomposition_from
      (cpc_re_unfold_pos_regexps regex) (Term.all_varsl [string, regex])
      string

  (* A RE_UNFOLD_POS component is a projection of one shared Hilbert-choice
     decomposition, not an independent opaque string.  Rebuilding the same
     choice predicate for every index makes all projections coherent while
     leaving the choice entirely theorem backed. *)
  fun cpc_re_unfold_pos_component string regex index =
    let
      val index = Arbint.toInt (intSyntax.int_of_term index)
        handle Overflow => cpc_skolem_error
          "cpc_re_unfold_pos_component" "component index is too large"
      val _ = if index >= 0 then () else cpc_skolem_error
        "cpc_re_unfold_pos_component" "component index is negative"
      val {regexps, witness, ...} =
        cpc_re_unfold_pos_decomposition string regex
      val _ = if index < List.length regexps then () else cpc_skolem_error
        "cpc_re_unfold_pos_component"
        "component index is outside the regular-expression concat"
    in
      listSyntax.mk_el
        (numSyntax.mk_numeral (Arbnum.fromInt index), witness)
    end

  fun cpc_string_law_const ty string_def seq_def =
    let
      val string = cpc_type_eq (ty, cpc_smtstr_ty)
      val definition = if string then string_def else seq_def
      val head = #1 (boolSyntax.strip_comb
        (boolSyntax.lhs (Thm.concl (Drule.SPEC_ALL definition))))
    in
      if string then head
      else Term.inst
        [{redex = Type.alpha, residue = listSyntax.dest_list_type ty}] head
    end

  fun cpc_string_skolem_parsefn token indices args =
    if not (List.null indices) then
      cpc_skolem_error "cpc_string_skolem_parsefn"
        (token ^ " does not accept indices")
    else
      case (token, args) of
        ("@re_unfold_pos_component", [string, regex, index]) =>
          (cpc_expect_smtstr token string;
           cpc_expect_reglan token regex;
           cpc_expect_int token index;
           cpc_re_unfold_pos_component string regex index)
      | ("@strings_deq_diff", [left, right]) =>
          (cpc_expect_same_sequence token left right;
           Term.list_mk_comb
             (cpc_string_law_const (Term.type_of left)
                cpcStringTheory.cpc_str_deq_diff_def
                cpcStringTheory.cpc_seq_deq_diff_def, args))
      | ("@strings_stoi_result", [string]) =>
          (cpc_expect_smtstr token string;
          cpc_opaque_skolem token
            (Type.--> (intSyntax.int_ty, intSyntax.int_ty)) args)
      | ("@strings_stoi_non_digit", [string]) =>
          (cpc_expect_smtstr token string;
           cpc_opaque_skolem token intSyntax.int_ty args)
      | ("@strings_itos_result", [integer]) =>
          (cpc_expect_int token integer;
          cpc_opaque_skolem token
            (Type.--> (intSyntax.int_ty, intSyntax.int_ty)) args)
      | ("@strings_num_occur", [left, right]) =>
          (cpc_expect_same_sequence token left right;
           cpc_opaque_skolem token intSyntax.int_ty args)
      | ("@strings_num_occur_re", [string, regex]) =>
          (cpc_expect_smtstr token string;
           cpc_expect_reglan token regex;
           cpc_opaque_skolem token intSyntax.int_ty args)
      | ("@strings_occur_index", [left, right]) =>
          (cpc_expect_same_sequence token left right;
          cpc_opaque_skolem token
            (Type.--> (intSyntax.int_ty, intSyntax.int_ty)) args)
      | ("@strings_occur_index_re", [string, regex]) =>
          (cpc_expect_smtstr token string;
           cpc_expect_reglan token regex;
          cpc_opaque_skolem token
            (Type.--> (intSyntax.int_ty, intSyntax.int_ty)) args)
      | ("@strings_replace_all_result", [sequence]) =>
          (ignore (cpc_sequence_element token sequence);
           cpc_opaque_skolem token
             (Type.--> (intSyntax.int_ty, Term.type_of sequence)) args)
      | ("@witness_string_length", [sort_marker]) =>
          cpc_string_law_const (Term.type_of sort_marker)
            cpcStringTheory.cpc_str_witness_length_def
            cpcStringTheory.cpc_seq_witness_length_def
      | _ => cpc_skolem_error "cpc_string_skolem_parsefn"
          ("malformed parameterized String skolem " ^ token)

  (* [parse] takes the [parameters] parameters of the skolem.  A skolem whose
     value is a function is printed applied to further arguments. *)
  type cpc_skolem_entry = {
    name: string,
    parameters: int,
    parse: string -> Term.term list -> Term.term list -> Term.term
  }

  fun cpc_skolem_entry parse (name, parameters) : cpc_skolem_entry =
    {name = name, parameters = parameters, parse = parse}

  fun cpc_skolem_parsefn ({parameters, parse, ...} : cpc_skolem_entry) token
      indices args =
    let
      val _ = List.length args >= parameters orelse cpc_skolem_error token
        (token ^ ": expected " ^ Int.toString parameters ^
         " explicit argument(s)")
      val (params, operands) =
        (List.take (args, parameters), List.drop (args, parameters))
      fun apply (operand, function) =
        Term.mk_comb (function, operand)
        handle Feedback.HOL_ERR _ => cpc_skolem_error token
          (token ^ " cannot be applied to " ^ Hol_pp.term_to_string operand)
    in
      List.foldl apply (parse token indices params) operands
    end

  (* The closed opaque-skolem inventory in cvc5 1.3.4's safe CPC
     signature: Cpc.eo plus Arrays/Builtin/Quantifiers/Sets/Strings and the
     seven Bag skolems from the expert signature. *)
  val cpc_parameterized_skolem_registry : cpc_skolem_entry list =
    [cpc_skolem_entry cpc_purify_parsefn ("@purify", 1),
     cpc_skolem_entry cpc_array_deq_diff_parsefn ("@array_deq_diff", 2),
     cpc_skolem_entry cpc_private_const_parsefn ("@const", 2),
     cpc_skolem_entry cpc_string_skolem_parsefn
       ("@re_unfold_pos_component", 3),
     cpc_skolem_entry cpc_string_skolem_parsefn ("@strings_deq_diff", 2),
     cpc_skolem_entry cpc_string_skolem_parsefn ("@strings_stoi_result", 1),
     cpc_skolem_entry cpc_string_skolem_parsefn ("@strings_stoi_non_digit", 1),
     cpc_skolem_entry cpc_string_skolem_parsefn ("@strings_itos_result", 1),
     cpc_skolem_entry cpc_string_skolem_parsefn ("@strings_num_occur", 2),
     cpc_skolem_entry cpc_string_skolem_parsefn ("@strings_num_occur_re", 2),
     cpc_skolem_entry cpc_string_skolem_parsefn ("@strings_occur_index", 2),
     cpc_skolem_entry cpc_string_skolem_parsefn ("@strings_occur_index_re", 2),
     cpc_skolem_entry cpc_string_skolem_parsefn
       ("@strings_replace_all_result", 1),
     cpc_skolem_entry cpc_string_skolem_parsefn ("@witness_string_length", 1),
     cpc_skolem_entry cpc_sets_deq_diff_parsefn ("@sets_deq_diff", 2),
     cpc_skolem_entry cpc_quantifiers_skolemize_parsefn
       ("@quantifiers_skolemize", 2),
     cpc_skolem_entry cpc_bag_skolem_parsefn ("@bags_deq_diff", 2),
     cpc_skolem_entry cpc_bag_skolem_parsefn ("@tables_group_part", 1),
     cpc_skolem_entry cpc_bag_skolem_parsefn
       ("@tables_group_part_element", 2),
     cpc_skolem_entry cpc_bag_skolem_parsefn ("@bags_map_sum", 3),
     cpc_skolem_entry cpc_bag_skolem_parsefn
       ("@bags_distinct_elements", 1),
     cpc_skolem_entry cpc_bag_skolem_parsefn
       ("@bags_distinct_elements_size", 1),
     cpc_skolem_entry cpc_bag_skolem_parsefn
       ("@bags_map_preimage_injective", 3)]

  val _ =
    let val names = List.map #name cpc_parameterized_skolem_registry
    in
      if HOLset.numItems (HOLset.addList (HOLset.empty String.compare, names))
         = List.length names then ()
      else cpc_skolem_error "cpc_parameterized_skolem_registry"
        "duplicate CPC parameterized-skolem name"
    end

  fun with_cpc_parameterized_skolems tmdict =
    List.foldl
      (fn (entry as {name, ...}: cpc_skolem_entry, dict) =>
        Library.extend_dict ((name, cpc_skolem_parsefn entry), dict))
      tmdict cpc_parameterized_skolem_registry

  fun cpc_function_sort token indices args =
    if token = "->" andalso List.null indices andalso
       List.length args >= 2 then
      let val (domains, range) = Lib.front_last args in
        boolSyntax.list_mk_fun (domains, range)
      end
    else raise ERR "function_sort"
      "expected a function sort with a domain and range"

  fun cpc_tuple_parsefn token indices args =
    raise ERR "cpc_tuple_parsefn"
      ("cvc5 tuples are not supported: " ^ token)

  (* [(update (sel x) v)], the normal form of cvc5's datatype update. *)
  fun cpc_update_parsefn token indices args =
    case (indices, args) of
      ([], [selected, value]) => SmtLib.datatype_update_term selected value
    | _ => raise ERR "cpc_update_parsefn"
        (token ^ " expects a selector and two arguments")

  (* [@bv_empty] is what the reader leaves where the empty vector itself is
     meant. *)
  fun cpc_bv_empty_parsefn token indices args =
    raise ERR "cpc_bv_empty_parsefn"
      ("HOL has no bit-vector of width 0, which the CPC term " ^ token ^
       " needs")

  (* Sorts that a proof can name although the logic of the goal does not have
     them.  [Char] is the element sort of [String] in cvc5's signature. *)
  fun with_cpc_sorts tydict =
    let
      fun add (name, parsefns, dict) =
        if Option.isSome (Redblackmap.peek (dict, name)) then dict
        else Redblackmap.insert (dict, name, parsefns)
      val tydict = List.foldl
        (fn (theory, dict) => Redblackmap.foldl add dict theory) tydict
        [SmtLib_Theories.Core.tydict, SmtLib_Theories.Ints.tydict,
         SmtLib_Theories.Reals.tydict,
         SmtLib_Theories.Fixed_Size_BitVectors.tydict,
         SmtLib_Theories.FloatingPoint.tydict,
         SmtLib_Theories.UnicodeStrings.tydict]
      fun sort ty token indices args =
        if List.null indices andalso List.null args then ty
        else raise ERR "with_cpc_sorts" (token ^ " takes no arguments")
      fun string_of_chars token indices args =
        case (indices, args) of
          ([], [_]) => cpc_smtstr_ty
        | _ => raise ERR "with_cpc_sorts" "malformed (Seq Char)"
      fun tuple token indices args =
        raise ERR "with_cpc_sorts"
          ("cvc5 tuples are not supported: " ^ token)
    in
      List.foldl Library.extend_dict tydict
        [("->", cpc_function_sort), ("Char", sort numSyntax.num),
         ("Seq Char", string_of_chars), ("Tuple", tuple),
         ("UnitTuple", tuple)]
    end

  fun with_cpc_literals (tydict, tmdict) =
    let
      fun ascription_parsefn token indices args =
        case (token, indices, args) of
          ("as", [], [term, sort]) =>
            if Type.compare (Term.type_of term, Term.type_of sort) = EQUAL
            then term
            else raise ERR "ascription_parsefn" "qualification sort mismatch"
        | _ => raise ERR "ascription_parsefn" "expected a qualified term"
      (* The source translation dictionary is deliberately as narrow as its
         declared logic.  CPC arithmetic lemmas may nevertheless contain
         rationals and their Real coercions, so add the mixed arithmetic
         overloads only while reading the proof. *)
      val tmdict = with_cpc_deindexed_entries tmdict
      (* cvc5 defines these as synonyms of the SMT-LIB conversions. *)
      val tmdict = List.foldl
        (fn ((synonym, name), dict) =>
          case Redblackmap.peek (dict, name) of
            SOME entries => Redblackmap.insert (dict, synonym, entries)
          | NONE => dict)
        tmdict [("int2bv", "int_to_bv"), ("bv2nat", "ubv_to_int")]
      val tmdict = Library.extend_dict (("as", ascription_parsefn),
        Library.union_dict tmdict SmtLib_Theories.Reals_Ints.tmdict)
      (* Both spellings of a sequence operator take strings and other
         sequences. *)
      val tmdict = List.foldl
        (fn ((string_name, sequence_name), dict) =>
          case Redblackmap.peek (dict, sequence_name) of
            SOME entries => Redblackmap.insert (dict, string_name, entries)
          | NONE => dict)
        tmdict SmtLib_Theories.Seq_Extensions.string_sequence_names
      val empty_word_language = Term.mk_comb
        (Term.prim_mk_const {Thy = "smtstring", Name = "reglan_to_re"},
         SmtLib_String_Literal.mk_string_term "")
      val tmdict = with_cpc_parameterized_skolems tmdict
      (* Behind the entries of the translation, which apply its own views
         of declared functions. *)
      val tmdict = Library.union_dict (Library.dict_from_list
        [("@", SmtLib_Theories.apply_operator "@")]) tmdict
      val tmdict = Library.extend_dict (("=", cpc_equality_parsefn),
        Library.extend_dict (("distinct", cpc_distinct_parsefn), tmdict))
    in
    (with_cpc_sorts tydict,
      List.foldl Library.extend_dict (with_cpc_fp_entries tmdict)
        (("_", cpc_literal_parsefn) ::
         ("@re.empty", SmtLib_Theories.K_zero_zero empty_word_language) ::
         ("update", cpc_update_parsefn) ::
         ("@bv_empty", cpc_bv_empty_parsefn) ::
         List.map (fn name => (name, cpc_tuple_parsefn))
           ["tuple", "tuple.unit", "tuple.select", "tuple.update"] @
         ("re.++", cpc_concat_parsefn "reglan_concat") ::
         ("re.union", cpc_concat_parsefn "reglan_union") ::
         ("re.inter", cpc_concat_parsefn "reglan_inter") ::
         List.map (fn name => (name, cpc_intreal_parsefn))
           ["to_int", "to_real", "int.pow2", "int.log2", "int.ispow2",
            "abs"] @
         List.map (fn name => (name, cpc_arith_total_parsefn))
           ["div_total", "mod_total", "/_total", "@int_div_by_zero",
            "@mod_by_zero", "@div_by_zero"] @
         List.map (fn name => (name, cpc_pow_parsefn))
           ["^", "**", "**_total"] @
         ("@indexed_root_predicate", cpc_root_predicate_parsefn) ::
         List.map (fn name => (name, cpc_bv_parsefn))
           ["bvsltbv", "bvultbv", "bvredand", "bvredor", "concat", "@bit",
            "@from_bools", "@bvsize", "@bv"]))
    end

  fun cpc_indexed_identifier declared name =
    name = "BitVec" orelse name = "FloatingPoint" orelse
    List.exists (fn (family, _) => family <> "_" andalso family = name)
      cpc_indexed_term_families orelse
    (not (declared name) andalso
     String.isPrefix "bv" name andalso String.size name > 2 andalso
     List.all Char.isDigit
       (String.explode (String.extract (name, 2, NONE))))

  fun parse_term dicts_ref raw_get_token =
    let
      (* Keep the lexical spelling through the shared term parser.  Its
         [symbol_key] callback selects the semantic dictionary key, while
         the marked spelling tells overload dispatch that a quoted atom may
         not fall through to the unquoted literal catch-all. *)
      val get_token = raw_get_token
      val first = get_token ()
      val first_semantic = cpc_semantic_token first
      fun ordinary tokens = SmtLib_Parser.parse_term_with_cfg cpc_cfg
        (Library.undo_look_ahead tokens get_token) (!dicts_ref)
    in
      if first_semantic <> "(" then ordinary [first]
      else
        let
          val marked_head = get_token ()
          val head = cpc_semantic_token marked_head
        in
          if marked_head = "_" orelse marked_head = "@" then
            let
              val first_operand = get_token ()
              val application_token =
                Library.undo_look_ahead [first_operand] get_token

              fun application_terms terms =
                let val token = application_token () in
                  if token = ")" then List.rev terms
                  else application_terms
                    (parse_term dicts_ref
                       (Library.undo_look_ahead [token]
                         application_token) :: terms)
                end
            in
              if marked_head = "_" andalso
                 cpc_indexed_identifier
                   (fn name => Option.isSome
                     (Redblackmap.peek (#2 (!dicts_ref), name)))
                   first_operand then
                ordinary ["(", marked_head, first_operand]
              else case application_terms [] of
                function :: arguments =>
                  if List.null arguments then
                    raise ERR "parse_term"
                      "CPC `_` application expects an argument"
                  else SmtLib_Parser.apply_term (Lib.snd (!dicts_ref))
                    "@" [] (function :: arguments)
              | [] => raise ERR "parse_term"
                  "CPC `_` application expects a function"
            end
          (* CPC declares [is] as a parameterized constant whose first
             explicit argument is a constructor symbol, rather than as the
             indexed identifier used by SMT-LIB.  Keep that symbol opaque
             until the datatype scrutinee has been typed; in particular, do
             not elaborate it as a nullary constructor application. *)
          else if head = "is" then
            let
              val constructor = get_token ()
              val _ =
                if constructor = "(" orelse constructor = ")" then
                  raise ERR "parse_term"
                    "CPC datatype tester expects a constructor symbol"
                else ()
              val scrutinee = parse_term dicts_ref get_token
              val _ = Library.expect_token ")" (get_token ())
              val constructor_parameter = Term.mk_var
                (cpc_symbol_name "parse_term" constructor,
                 Type.gen_tyvar ())
              val (_, tmdict) = !dicts_ref
            in
              SmtLib_Parser.apply_term tmdict "is"
                [constructor_parameter] [scrutinee]
            end
          else if head = "forall" orelse head = "exists" orelse
                  head = "lambda" then
            let
              val binders = get_token ()
              fun bind vars body =
                let
                  val _ = if List.null vars then
                    raise ERR "parse_term" "CPC binder list must be nonempty"
                    else ()
                  val term = build_cpc_binder head (vars, body)
                  val _ = record_cpc_binder_block
                    (head, List.length vars, term)
                in
                  term
                end
            in
              case lookup_cpc_list binders of
                SOME vars =>
                  let
                    val body = with_cpc_binders vars
                      (fn () => parse_term dicts_ref get_token) ()
                    val _ = Library.expect_token ")" (get_token ())
                  in
                    bind vars body
                  end
              | NONE =>
                  if binders = "(" then
                    let
                      val binder_head = get_token ()
                      fun inline_binders terms =
                        let val token = get_token () in
                          if token = ")" then List.rev terms
                          else inline_binders
                            (parse_term dicts_ref
                              (Library.undo_look_ahead [token] get_token) ::
                             terms)
                        end
                    in
                      if binder_head = "@list" then
                        let
                          val vars = inline_binders []
                          val body = with_cpc_binders vars
                            (fn () => parse_term dicts_ref get_token) ()
                          val _ = Library.expect_token ")" (get_token ())
                        in
                          bind vars body
                        end
                      else ordinary
                        ["(", marked_head, binders, binder_head]
                    end
                  else raise ERR "parse_term"
                    ("undefined CPC @list alias " ^ binders ^
                     " (known aliases: " ^
                     String.concatWith ", "
                       (cpc_list_names ()) ^ ")")
            end
          else ordinary ["(", marked_head]
        end
    end

  val cpc_nary_operators = CPC_RareInstance.cpc_nary_operators

  val raw_bv_empty = RawAtom "@bv_empty"

  fun is_raw_bv_empty (RawAtom "@bv_empty") = true
    | is_raw_bv_empty _ = false

  (* Replay a buffered tree without allocating a flat list of its tokens. *)
  fun raw_token_stream_using enter_list raw exhausted =
    let
      val pending = ref [raw]
      val parents = ref []
      fun next () =
        case !pending of
          RawAtom token :: siblings => (pending := siblings; token)
        | RawList children :: siblings =>
            (enter_list children;
             parents := siblings :: !parents; pending := children; "(")
        | [] => (case !parents of
            siblings :: rest => (parents := rest; pending := siblings; ")")
          | [] => exhausted ())
      fun finished () = null (!pending) andalso null (!parents)
    in (next, finished) end

  fun raw_token_stream raw exhausted =
    raw_token_stream_using (fn _ => ()) raw exhausted

  fun exact_application head operands =
    ApplicationProvenance (head, operands)

  (* Equality endpoints are semantic inputs to omitted SYM, TRANS,
     EQ_RESOLVE, and CONG.  Retain their boundary even when both endpoints
     are conjunction-free; AtomicProvenance for the whole equality would
     erase which exact side an equality-consuming route selected. *)
  fun sparse_equality left right = EqualityProvenance (left, right)

  fun extend_lexical_provenance bindings environment =
    (* Keep the first binding when spellings resolve to the same key. *)
    List.foldr (fn ((bound, provenance), saved) =>
      Redblackmap.insert (saved, provenance_key bound, provenance))
      environment bindings

  fun sorted_binder_names binders =
    let
      fun names [] = SOME []
        | names (RawList [RawAtom name, _] :: rest) =
            Option.map (fn tail => name :: tail) (names rest)
        | names _ = NONE
    in names binders end

  (* Only sorted variables and explicit alias atoms have lexical keys.
     Descriptors and whole-list aliases contribute binder arity without
     introducing a bare name into the body dictionary. *)
  fun binder_scope raw =
    case raw of
      RawList (RawAtom "@list" :: binders) =>
        let
          fun binder_name (RawAtom alias) = SOME alias
            | binder_name (RawList
                [RawAtom "@var", RawAtom name, _]) =
                (ignore (cpc_var_name name); NONE)
            | binder_name _ = raise ERR "provenance_of_raw"
                "unsupported CPC inline binder"
        in
          SOME (List.length binders, List.mapPartial binder_name binders)
          handle Feedback.HOL_ERR _ => NONE
        end
    | RawList binders =>
        Option.map (fn names => (List.length names, names))
          (sorted_binder_names binders)
    | RawAtom alias =>
        (case lookup_cpc_list alias of
           SOME variables =>
             if not (List.null variables) andalso
                List.all Term.is_var variables then
               SOME (List.length variables, [])
             else NONE
         | NONE => NONE)

  fun let_bindings environment raw =
    case raw of
      RawList bindings =>
        let
          fun binding (RawList [RawAtom name, rhs]) =
                (provenance_key name,
                 provenance_of_raw_in environment rhs)
            | binding _ = raise ERR "provenance_of_raw"
                "unsupported SMT-LIB let binding"
        in
          SOME (List.map binding bindings)
          handle Feedback.HOL_ERR _ => NONE
        end
    | _ => NONE

  (* The operator of an application whose operator has parameters, with
     these and the operands. *)
  and parameterized_application raw =
    let
      fun atoms names =
        List.foldr (fn (RawAtom name, SOME rest) => SOME (name :: rest)
                     | _ => NONE) (SOME []) names
      fun application name parameters operands =
        Option.map (fn parameters => (name, parameters, operands))
          (atoms parameters)
    in
      case raw of
        RawList (RawList (RawAtom "_" :: RawAtom name :: parameters) ::
            operands) => application name parameters operands
      | RawList [RawAtom "update", RawList [selector, record], value] =>
          application "update" [selector] [record, value]
      | RawList (RawAtom name :: operands) =>
          (case List.find (fn (family, _) => family = name)
               cpc_indexed_term_families of
             SOME (_, count) =>
               if name <> "_" andalso List.length operands >= count then
                 application name (List.take (operands, count))
                   (List.drop (operands, count))
               else NONE
           | NONE => NONE)
      | _ => NONE
    end

  and provenance_of_raw_in environment raw =
    case parameterized_application raw of
      SOME (name, parameters, operands) =>
        exact_application name
          (List.map ParameterProvenance parameters @
           List.map (provenance_of_raw_in environment) operands)
    | NONE => provenance_of_application environment raw

  and provenance_of_application environment raw =
    case raw of
      RawAtom token =>
        (case Redblackmap.peek (environment, provenance_key token) of
           SOME provenance => provenance
         | NONE =>
             (case lookup_term_provenance token of
                SOME provenance => provenance
              | NONE => AtomicProvenance))
    | RawList (RawAtom "and" :: operands) =>
        if List.length operands >= 2 then
          ConjunctionProvenance
            (ParsedConjunction,
             List.map (provenance_of_raw_in environment) operands)
        else UnavailableProvenance
          "parsed CPC conjunction has fewer than two operands"
    | RawList [RawAtom "=", left, right] =>
        sparse_equality (provenance_of_raw_in environment left)
          (provenance_of_raw_in environment right)
    | RawList (RawAtom "!" :: term :: _) =>
        provenance_of_raw_in environment term
    | RawList (RawAtom "@var" :: _) => AtomicProvenance
    | RawList (RawAtom "as" :: _) => AtomicProvenance
    | RawList (RawAtom "_" :: _) => AtomicProvenance
    | RawList (RawAtom "@const" :: _) => AtomicProvenance
    | RawList (RawAtom "@witness_string_length" :: _ :: operands) =>
        exact_application "@witness_string_length"
          (List.map (provenance_of_raw_in environment) operands)
    | RawList (RawList (RawAtom "_" :: RawAtom head :: _) :: operands) =>
        exact_application head
          (List.map (provenance_of_raw_in environment) operands)
    | RawList [RawAtom head, binders, body] =>
        if head = "forall" orelse head = "exists" orelse
           head = "lambda"
         then
          (case binder_scope binders of
             SOME (size, names) => BinderBlockProvenance (head, size,
               provenance_of_raw_in
                 (extend_lexical_provenance
                   (List.map (fn name =>
                      (provenance_key name, AtomicProvenance)) names)
                   environment) body)
           | NONE => UnavailableProvenance
               ("unsupported " ^ head ^ " binder provenance"))
        else if head = "let" then
          (case let_bindings environment binders of
             SOME bindings =>
               provenance_of_raw_in
                 (extend_lexical_provenance bindings environment) body
           | NONE => UnavailableProvenance
               "unsupported SMT-LIB let provenance")
        else if Lib.mem head cpc_fp_private_names then AtomicProvenance
        else exact_application head
          [provenance_of_raw_in environment binders,
           provenance_of_raw_in environment body]
    | RawList (RawAtom head :: operands) =>
        if List.exists (Lib.equal head)
             ("@fp.RMBITBLAST" :: cpc_fp_private_names) then
          AtomicProvenance
        else if head = "match" orelse head = "par" then
          UnavailableProvenance
            ("unsupported binding form " ^ head)
        else exact_application head
          (List.map (provenance_of_raw_in environment) operands)
    | RawList entries =>
        exact_application "<computed-head>"
          (List.map (provenance_of_raw_in environment) entries)

  (* Stream tokens from the normalized tree's list tails. *)
  fun elaborate_normalized_term dicts_ref raw =
    let
      val (next_token, finished) = raw_token_stream_using (fn _ => ()) raw
        (fn () => raise ERR "parse_located_term"
          "internal CPC occurrence token stream exhausted")
      val parsed_term = parse_term dicts_ref next_token
      val _ = finished () orelse
        raise ERR "parse_located_term"
          "internal CPC occurrence parser left trailing tokens"
    in parsed_term end

  (* The reader of proof terms.  It reads a term into the raw tree of its
     normal form, rewriting each list as it closes, so that no pass over the
     finished tree is needed.  These are all the rewrites.

     - A datatype tester [(is C x)] or [(is (as C T) x)] becomes the standard
       [((_ is C) x)].
     - A datatype update [(update sel x v)] or [((_ update sel) x v)] becomes
       [(update (sel x) v)].
     - A higher-order application [(_ f x)] becomes [(@ f x)]; indexed
       identifiers and the indexed heads of applications stay as they are.
     - The list-packed elements of [set.insert] become its operands.
     - [(@purify t)] is [t], and [(@purify f x y)] is [(@ f x y)].
     - [(and)] is [true], [(or)] is [false], and an operator of
       [cpc_nary_operators] applied to one operand is that operand.
     - cvc5 prints the bit-vector of width 0 as [@bv_empty] or [(@bv n 0)].
       That, and every name defined or let-bound as it, becomes the atom
       [@bv_empty].  Empty operands of [concat] and [@from_bools], and empty
       [let] bindings, are dropped, so that the atom remains only where the
       empty vector itself is meant.  A [@from_bools] that ends another one
       is spliced into it.

     A list of any other shape, malformed ones included, stays as it is. *)

  (* A width that does not elaborate on its own, such as one that uses a
     bound name, is left to the elaboration of the whole term. *)
  fun is_zero_width dicts_ref width =
    let
      fun elaborates_to_zero () =
        not (Arbnum.< (Arbnum.zero,
          cpc_bv_width (elaborate_normalized_term dicts_ref width)))
        handle Feedback.HOL_ERR _ => false
    in
      case width of
        RawAtom token =>
          if List.all Char.isDigit (String.explode token) then token = "0"
          else elaborates_to_zero ()
      | _ => elaborates_to_zero ()
    end

  fun is_nary operator = List.exists (Lib.equal operator) cpc_nary_operators

  (* [concat] and [@from_bools], which conses bits onto a bit-vector. *)
  fun rewrite_bits head operands =
    let val kept = List.filter (not o is_raw_bv_empty) operands
    in
      case (head, kept, List.rev kept) of
        (_, [], _) => raw_bv_empty
      | ("concat", [only], _) => only
      | ("@from_bools", _, RawList (RawAtom "@from_bools" :: tail) :: bits) =>
          RawList (RawAtom head :: List.revAppend (bits, tail))
      | _ => RawList (RawAtom head :: kept)
    end

  fun datatype_tester constructor scrutinee =
    RawList [RawList [RawAtom "_", RawAtom "is", constructor], scrutinee]

  fun datatype_update selector record value =
    RawList [RawAtom "update", RawList [selector, record], value]

  (* The normal form of the list [entries], each of them in normal form. *)
  fun rewrite_list indexed_head is_zero_width splice_list entries =
    case entries of
      RawAtom head :: operands =>
        (case (head, operands) of
           ("_", RawAtom name :: _) =>
             if indexed_head name then RawList entries
             else RawList (RawAtom "@" :: operands)
         | ("_", _) => RawList (RawAtom "@" :: operands)
         | ("concat", _) => rewrite_bits head operands
         | ("@from_bools", _) => rewrite_bits head operands
         | ("@bv", [_, width]) =>
             if is_zero_width width then raw_bv_empty
             else RawList entries
         | ("is", [constructor as RawAtom _, scrutinee]) =>
             datatype_tester constructor scrutinee
         | ("is", [RawList [RawAtom "as", constructor as RawAtom _, _],
             scrutinee]) => datatype_tester constructor scrutinee
         | ("update", [selector, record, value]) =>
             datatype_update selector record value
         | ("set.insert",
             [RawList (RawAtom "@list" :: (elements as _ :: _)), set]) =>
             RawList (RawAtom head :: elements @ [set])
         | ("set.insert", [RawAtom name, set]) =>
             (case splice_list name of
                SOME (items as _ :: _) =>
                  RawList (RawAtom head :: items @ [set])
              | _ => RawList entries)
         | ("@purify", [payload]) => payload
         | ("@purify", _ :: _ :: _) => RawList (RawAtom "@" :: operands)
         | ("let", [RawList [], body]) => body
         | ("and", []) => RawAtom "true"
         | ("or", []) => RawAtom "false"
         | (_, [operand]) =>
             if is_nary head then operand else RawList entries
         | _ => RawList entries)
    | [RawList [RawAtom "_", RawAtom "update", selector], record, value] =>
        datatype_update selector record value
    | _ => RawList entries

  val empty_cpc_list =
    listSyntax.mk_list ([], Type.mk_vartype "'cpc_list")

  fun with_spliced_operands dicts_ref [] = dicts_ref
    | with_spliced_operands dicts_ref operands =
        let
          val (sorts, terms) = !dicts_ref
          fun bind ((key, item : located_term), dict) =
            Library.extend_dict
              ((key, SmtLib_Theories.K_zero_zero (#term item)), dict)
        in ref (sorts, List.foldl bind terms operands) end

  fun read_normal_term dicts_ref get_token =
    let
      val spliced = ref (0, [] : (string * located_term) list)
      (* The list elements already elaborate in their defining scope. Give
         each a private name in this occurrence, as in a rule instance. *)
      fun splice item =
        if Term.aconv (#term item) empty_cpc_list then raw_bv_empty
        else
          let
            val (index, operands) = !spliced
            val key = "\001CPCListOperand:" ^ Int.toString index
            val _ = spliced := (index + 1, (key, item) :: operands)
          in RawAtom key end
      fun raw token =
        read_raw_term (Library.undo_look_ahead [token] get_token)
      fun without_name (name, (empty, locals)) =
        let val key = provenance_key name
        in
          ((if Redblackmap.inDomain (empty, key) then
              #1 (Redblackmap.remove (empty, key))
            else empty),
           HOLset.add (locals, key))
        end
      fun rewrite (_, locals) entries =
        let
          fun declared name =
            HOLset.member (locals, name) orelse
            Redblackmap.inDomain (#2 (!dicts_ref), name)
          fun width term =
            let
              val dicts = with_spliced_operands dicts_ref (#2 (!spliced))
            in
              if HOLset.isEmpty locals then is_zero_width dicts term
              else
                let
                  val (sorts, terms) = !dicts
                  fun remove (name, map) =
                    if Redblackmap.inDomain (map, name) then
                      #1 (Redblackmap.remove (map, name))
                    else map
                in
                  is_zero_width (ref (sorts, HOLset.foldl remove terms locals))
                    term
                end
            end
          fun splice_list name =
            if HOLset.member (locals, provenance_key name) then NONE
            else Option.map (List.map splice) (lookup_located_cpc_list name)
        in
          rewrite_list (cpc_indexed_identifier declared) width
            splice_list entries
        end
      (* The names that may stand for the empty bit-vector here. *)
      fun term scope "(" = list scope (get_token ())
        | term _ ")" =
            raise ERR "read_normal_term" "unexpected closing parenthesis"
        | term (empty, _) token =
            if Redblackmap.numItems empty = 0 then RawAtom token
            else case Redblackmap.peek (empty, provenance_key token) of
              SOME empty_vector =>
                if empty_vector () then raw_bv_empty else RawAtom token
            | NONE => RawAtom token
      (* The list that [token] starts, after its "(". *)
      and list _ ")" = RawList []
        | list empty "let" = rewrite empty (let_entries empty)
        | list empty "forall" = binder empty "forall"
        | list empty "exists" = binder empty "exists"
        | list empty "lambda" = binder empty "lambda"
        | list empty "!" =
            let
              val first = get_token ()
            in
              if first = ")" then RawList [RawAtom "!"]
              else
                let val body = term empty first
                in ignore (raw_rest []); body end
            end
        | list _ "as" = RawList (RawAtom "as" :: raw_rest [])
        | list _ "@var" = RawList (RawAtom "@var" :: raw_rest [])
        | list empty "is" =
            rewrite empty
              (RawAtom "is" :: metadata_after empty 0 [])
        | list empty "(" =
            rewrite empty
              (head_list empty (get_token ()) :: rest empty [])
        | list empty token =
            let val operands =
              case cpc_sort_operand token of
                SOME before_sort => metadata_after empty before_sort []
              | NONE => rest empty []
            in rewrite empty (RawAtom token :: operands) end
      (* A list in head position: [(_ f i)] is an indexed identifier or
         the indexed head of an application and stays as it is. *)
      and head_list empty "_" =
        (case get_token () of
           ")" => RawList [RawAtom "_"]
         | name =>
             RawList (RawAtom "_" :: RawAtom name ::
               (if name = "is" orelse name = "update" then raw_rest []
                else rest empty [])))
        | head_list empty token = list empty token
      and rest empty entries =
        case get_token () of
          ")" => List.rev entries
        | token => rest empty (term empty token :: entries)
      and binder scope head =
        let
          val binding = raw (get_token ())
          val inner = case binding of
              RawList binders =>
                List.foldl without_name scope
                  (Option.getOpt (sorted_binder_names binders, []))
            | _ => scope
        in RawList (RawAtom head :: binding :: rest inner []) end
      and raw_rest entries =
        case get_token () of
          ")" => List.rev entries
        | token => raw_rest (raw token :: entries)
      and metadata_after empty remaining entries =
        case get_token () of
          ")" => List.rev entries
        | token =>
            if remaining = 0 then rest empty (raw token :: entries)
            else metadata_after empty (remaining - 1)
              (term empty token :: entries)
      and let_entries empty =
        case get_token () of
          ")" => [RawAtom "let"]
        | "(" =>
            let val (bindings, inner) = let_bindings empty empty []
            in RawAtom "let" :: RawList bindings :: rest inner [] end
        | token => RawAtom "let" :: term empty token :: rest empty []
      (* A binding pairs a name with a value; it is not an application.  The
         values are read outside the [let]; [inner] is for its body. *)
      and let_bindings empty inner bindings =
        case get_token () of
          ")" => (List.rev bindings, inner)
        | "(" =>
            (case binding empty of
               binding as [RawAtom name, value] =>
                 let
                   val key = provenance_key name
                   val protected as (visible, locals) = without_name (name, inner)
                 in
                   if is_raw_bv_empty value then
                     let_bindings empty
                       (Redblackmap.insert (visible, key, fn () => true), locals)
                       bindings
                   else let_bindings empty protected (RawList binding :: bindings)
                 end
             | binding =>
                 let_bindings empty inner (RawList binding :: bindings))
        | token =>
            let_bindings empty inner (term empty token :: bindings)
      (* The entries of a binding, after its "(".  The name that it binds is
         read as written, even if it stands for the empty vector outside. *)
      and binding empty =
        case get_token () of
          ")" => []
        | name => rest empty [RawAtom name]
      val raw = term (!(cpc_empty_vectors ()), HOLset.empty String.compare)
        (get_token ())
    in (raw, #2 (!spliced)) end

  (* The normal form of a term that was read raw. *)
  fun normalize_located_term dicts_ref source =
    read_normal_term dicts_ref (Lib.fst (raw_token_stream source
      (fn () => raise ERR "normalize_located_term"
        "internal CPC occurrence token stream exhausted")))

  (* The raw occurrence tree retains each conjunction's operand boundaries. *)
  fun locate_normalized_term dicts_ref (raw, operands) : located_term =
    let
      val term = elaborate_normalized_term
        (with_spliced_operands dicts_ref operands) raw
      val provenance = extend_lexical_provenance
        (List.map (fn (key, item : located_term) => (key, #provenance item))
          operands) (Redblackmap.mkDict String.compare)
    in
      {term = term, provenance = provenance_of_raw_in provenance raw}
    end

  fun elaborate_located_term dicts_ref source =
    locate_normalized_term dicts_ref
      (normalize_located_term dicts_ref source)

  fun parse_located_term dicts_ref get_token =
    locate_normalized_term dicts_ref (read_normal_term dicts_ref get_token)

  fun unavailable_term reason term : located_term =
    {term = term, provenance = UnavailableProvenance reason}

  (* Where CPC gives an argument or a list element, the empty bit-vector is
     the empty [:list]. *)
  val empty_bv_argument =
    unavailable_term "empty CPC bit-vector list" empty_cpc_list

  fun parse_argument dicts_ref get_token =
    let
      val normal as (raw, _) = read_normal_term dicts_ref get_token
    in
      if is_raw_bv_empty raw then empty_bv_argument
      else locate_normalized_term dicts_ref normal
    end

  (* Keep the lexical scope of a source operand so its original type can
     be recovered even when elaboration inserted a real coercion. *)
  datatype arithmetic_source = ArithmeticSource of
    arithmetic_form * (unit -> Type.hol_type)
  and arithmetic_form = SourceAtom of string
    | SourceCall of string * (unit -> arithmetic_source) list
    | OtherSource

  fun arithmetic_source context raw =
    let
      val empty = Redblackmap.mkDict String.compare
      fun inspect (context : term_context) locals enclose raw =
        let
          fun source form = ArithmeticSource (form, fn () =>
            Susp.force (suspend_term context (fn dicts =>
              let
                val (body, operands) =
                  normalize_located_term dicts (enclose raw)
              in Term.type_of (elaborate_normalized_term
                (with_spliced_operands dicts operands) body) end)))
        in
          case raw of
            RawAtom token =>
              (case Redblackmap.peek (locals, provenance_key token) of
                 SOME binding => binding ()
               | NONE =>
                   (case Redblackmap.peek (#definitions context,
                         provenance_key token) of
                    SOME (Definition {raw = rhs, context = origin,
                        value = TermAlias {located, ...}}) =>
                      let
                        val ArithmeticSource (form, _) =
                          inspect origin empty Lib.I rhs
                      in ArithmeticSource (form, fn () =>
                        Term.type_of (#term (Susp.force located))) end
                  | _ => source (SourceAtom token)))
          | RawList (RawAtom "!" :: body :: _) =>
              inspect context locals enclose body
          | RawList [RawAtom "let", binder as RawList declarations, body] =>
              let
                fun bind (RawList [RawAtom name, rhs], environment) =
                      Redblackmap.insert (environment, provenance_key name,
                        fn () => inspect context locals enclose rhs)
                  | bind (_, environment) = environment
                fun close operand = enclose
                  (RawList [RawAtom "let", binder, operand])
              in inspect context (List.foldr bind locals declarations)
                   close body end
          | RawList (RawAtom operator :: operands) =>
              source (SourceCall (operator, List.map (fn operand => fn () =>
                inspect context locals enclose operand) operands))
          | _ => source OtherSource
        end
    in inspect context empty Lib.I raw end

  fun parse_reduction_argument dicts_ref get_token =
    let
      val raw = read_raw_term get_token
      val {term, provenance} = elaborate_located_term dicts_ref raw
      val (_, operands) = boolSyntax.strip_comb term
      fun is_numeral token =
        let val digits = if String.isPrefix "-" token then
                String.extract (token, 1, NONE) else token
        in digits <> "" andalso CharVector.all Char.isDigit digits end
      fun integer_divisor (ArithmeticSource (form, _)) =
        ArithmeticReductionProvenance
          (case form of
             SourceAtom token => if is_numeral token then IntegerNumeralDivisor
                                 else IntegerExpressionDivisor
           | _ => IntegerExpressionDivisor)
      fun source_sort tm (ArithmeticSource (_, sort)) =
        if intrealSyntax.is_real_of_int tm andalso
           Type.compare (sort (), intSyntax.int_ty) = EQUAL then ReductionInt
        else ReductionReal
      (* A variadic spelling has the same outer pair as the explicit
         left-associated form. The prefix of a real division is Real. *)
      fun division head args =
        case (head, List.rev args, operands) of
          ("/", denominator :: prefix :: rest, [left, right]) =>
            ArithmeticReductionProvenance (RealDivisionOperands
              ((if List.null rest then source_sort left (prefix ())
                else ReductionReal), source_sort right (denominator ())))
        | ("div_total", denominator :: _ :: _, _) =>
            integer_divisor (denominator ())
        | ("mod_total", [denominator, _], _) =>
            integer_divisor (denominator ())
        | _ => provenance
      fun observe (ArithmeticSource (SourceCall (head, [operand]), _)) =
            if head = "@purify" orelse is_nary head then observe (operand ())
            else provenance
        | observe (ArithmeticSource (SourceCall (head, args), _)) =
            division head args
        | observe _ = provenance
    in {term = term,
        provenance = observe (arithmetic_source (term_context dicts_ref) raw)}
    end

  fun parse_list_element dicts_ref get_token =
    let
      val (raw, operands) = read_normal_term dicts_ref get_token
    in
      if is_raw_bv_empty raw then empty_cpc_list
      else elaborate_normalized_term (with_spliced_operands dicts_ref operands)
        raw
    end

  fun skip_sexp get_token =
    let
      fun skip depth =
        case get_token () of
          "(" => skip (depth + 1)
        | ")" => if depth = 0 then () else skip (depth - 1)
        | _ => skip depth
    in
      skip 0
    end

  (* Read the remainder of a declaration after its command name.  We use the
     token copy both to decide whether it redeclares a symbol already supplied
     by HolSmt's translation dictionaries and, when it does not, to feed the
     ordinary SMT-LIB declaration parsers. *)
  fun declaration_tokens get_token =
    let
      fun loop depth acc =
        let val token = get_token () in
          case token of
            "(" => loop (depth + 1) (token :: acc)
          | ")" => if depth = 0 then List.rev (token :: acc)
                   else loop (depth - 1) (token :: acc)
          | _ => loop depth (token :: acc)
        end
    in
      loop 0 []
    end

  type term_declaration = {
    key: string,
    name: string,
    domain: Type.hol_type list,
    range: Type.hol_type,
    parse: Term.term SmtLib_Parser.parse_fn
  }

  fun parse_term_declaration parse_domain get_token (tydict, _) =
    let
      val marked_name = get_token ()
      val key = cpc_symbol_key "parse_declaration" marked_name
      val name = cpc_symbol_name "parse_declaration" marked_name
      val domain =
        if parse_domain then parse_cpc_type_list get_token tydict
        else []
      val range = parse_cpc_type get_token tydict
      val _ = Library.expect_token ")" (get_token ())
      val tm = cpc_source_variable (cpc_declared_variables ())
        (name, boolSyntax.list_mk_fun (domain, range))
      fun parse _ indices args =
        if not (List.null indices) orelse
           (parse_domain andalso
            List.length args <> List.length domain) then
          raise ERR ("<" ^ name ^ ">")
            "wrong number of CPC declaration arguments"
        else
          Term.list_mk_comb (tm, args)
          handle Feedback.HOL_ERR holerr =>
            raise ERR ("<" ^ name ^ ">")
              ("ill-typed CPC declaration application: " ^
               Feedback.message_of holerr)
    in
      {key = key, name = name, domain = domain,
       range = range, parse = parse}
    end

  fun declaration_compatible tmdict
      ({key, domain, range, ...}: term_declaration) =
    let
      fun make_args _ [] = []
        | make_args index (ty :: rest) =
            Term.mk_var
              ("cpc_decl_arg" ^ Int.toString index, ty) ::
            make_args (index + 1) rest
      (* CPC may curry a source symbol's sort differently from the source
         declaration (e.g. [(declare-fun f (A) (Array B Bool))] becomes
         [(declare-const f (-> A (Array B Bool)))]), and HOL reads arrays
         as functions.  The dictionary entry fixes the arity it accepts,
         so try every split of the declared HOL type into arguments and
         result. *)
      val candidates =
        case Redblackmap.peek (tmdict, key) of
          SOME parsefns => parsefns
        | NONE => []
      fun compatible_signature parsefn (argument_types, result_type) =
        Type.compare
          (Term.type_of
             (parsefn (SmtLib_Parser.proof_symbol_text key) []
               (make_args 0 argument_types)),
           result_type) = EQUAL
        handle Feedback.HOL_ERR _ => false
             | _ => false
      fun compatible declared_type parsefn =
        let
          fun splits reversed_args result_type =
            compatible_signature parsefn (List.rev reversed_args,result_type)
            orelse
            (case Lib.total Type.dom_rng result_type of
               NONE => false
             | SOME (argument,next_result) =>
                 splits (argument :: reversed_args) next_result)
        in splits [] declared_type end
    in
      case candidates of [] => false
      | _ => List.exists
          (compatible (boolSyntax.list_mk_fun (domain, range))) candidates
    end

  (* A compatible redeclaration may apply the source symbol to more
     arguments than its source entry takes (e.g. [(set_of a x)] for a
     one-argument [set_of] with a set result).  Apply the source entry to
     the longest argument prefix it accepts, and the result to the rest. *)
  fun curried_source_parse sources token indices args =
    let
      fun try_sources _ [] = NONE
        | try_sources prefix (parsefn :: rest) =
            SOME (parsefn token indices prefix)
            handle SmtLib_Theories.ParseDecline (Feedback.HOL_ERR _) =>
              try_sources prefix rest
      fun split k =
        if k < 0 then
          SmtLib_Theories.decline ("<" ^ token ^ ">")
            "wrong number of arguments"
        else
          case try_sources (List.take (args, k)) sources of
            SOME head =>
              (Term.list_mk_comb (head, List.drop (args, k))
               handle Feedback.HOL_ERR holerr =>
                 SmtLib_Theories.decline ("<" ^ token ^ ">")
                   ("ill-typed CPC application: " ^
                    Feedback.message_of holerr))
          | NONE => split (k - 1)
    in
      split (List.length args)
    end

  fun parse_or_keep_term_declaration parse_domain dicts_ref get_token =
    let
      val tokens = declaration_tokens get_token
      val declaration = parse_term_declaration parse_domain
        (Library.undo_look_ahead tokens get_token) (!dicts_ref)
      val (tydict, tmdict) = !dicts_ref
      val {key, name, parse, ...} = declaration
      val source_symbol = set_member (!(cpc_source_term_symbols ())) key
      val proof_symbol = set_member (!(cpc_proof_term_symbols ())) key
      val builtin_symbol = set_member (!(cpc_reserved_symbols ())) key orelse
        set_member (!(cpc_reserved_symbols ())) name
      fun incompatible () = raise ERR "parse_declaration"
        ("incompatible redeclaration of CPC symbol " ^ name)
    in
      if builtin_symbol then
        raise ERR "parse_declaration"
          ("CPC declaration may not shadow builtin symbol " ^ name)
      else if proof_symbol then
        raise ERR "parse_declaration"
          ("duplicate CPC declaration of symbol " ^ name)
      else if source_symbol then
        if declaration_compatible tmdict declaration then
          dicts_ref := (tydict, Library.extend_dict ((key,
            curried_source_parse
              (Option.getOpt (Redblackmap.peek (tmdict, key), []))),
            tmdict))
        else incompatible ()
      else if Option.isSome (Redblackmap.peek (tmdict, key)) then
        incompatible ()
      else
        (dicts_ref :=
           (tydict, Library.extend_dict ((key, parse), tmdict));
         cpc_proof_term_symbols () :=
           HOLset.add (!(cpc_proof_term_symbols ()), key))
    end

  val parse_declare_const = false
  val parse_declare_fun = true

  fun parse_declare_sort get_token (tydict, tmdict) =
    let
      val marked_name = get_token ()
      val key = cpc_symbol_key "parse_declare_sort" marked_name
      val name = cpc_symbol_name "parse_declare_sort" marked_name
      val arity_text = get_token ()
      val arity =
        case Int.fromString arity_text of
          SOME value =>
            if value < 0 then raise ERR "parse_declare_sort"
              "CPC sort arity must be non-negative"
            else value
        | NONE => raise ERR "parse_declare_sort"
            "CPC sort arity must be a numeral"
      val _ = Library.expect_token ")" (get_token ())
      val ty = Type.mk_vartype ("'cpc_" ^ name)
      fun parsefn _ indices args =
        if List.null indices andalso arity = 0 andalso List.null args then ty
        else raise ERR ("<" ^ name ^ ">") "wrong number of arguments"
    in
      {key = key, name = name, arity = arity, parse = parsefn,
       dicts = (tydict, tmdict)}
    end

  fun sort_declaration_compatible tydict key arity =
    let
      val arguments = List.tabulate (arity, fn index =>
        Type.mk_vartype ("'cpc_sort_arg" ^ Int.toString index))
    in
      case Redblackmap.peek (tydict, key) of
        NONE => false
      | SOME parsefns => List.exists
          (fn parsefn =>
            (ignore
               (parsefn (SmtLib_Parser.proof_symbol_text key) [] arguments);
             true)
            handle Feedback.HOL_ERR _ => false
                 | _ => false) parsefns
    end

  fun parse_or_keep_sort_declaration dicts_ref get_token =
    let
      val tokens = declaration_tokens get_token
      val declaration = parse_declare_sort
        (Library.undo_look_ahead tokens get_token) (!dicts_ref)
      val {key, name, arity, parse, dicts = (tydict, tmdict)} = declaration
      val source_symbol = set_member (!(cpc_source_sort_symbols ())) key
      val proof_symbol = set_member (!(cpc_proof_sort_symbols ())) key
      val builtin_symbol = set_member (!(cpc_reserved_symbols ())) key orelse
        set_member (!(cpc_reserved_symbols ())) name
    in
      if builtin_symbol then
        raise ERR "parse_declaration"
          ("CPC declaration may not shadow builtin sort " ^ name)
      else if proof_symbol then
        raise ERR "parse_declaration"
          ("duplicate CPC declaration of sort " ^ name)
      else if source_symbol then
        if sort_declaration_compatible tydict key arity then ()
        else raise ERR "parse_declaration"
          ("incompatible redeclaration of CPC sort " ^ name)
      else if arity <> 0 then
        raise ERR "parse_declaration"
          ("unsupported non-nullary CPC sort declaration " ^ name)
      else if Option.isSome (Redblackmap.peek (tydict, key)) then
        raise ERR "parse_declaration"
          ("incompatible redeclaration of CPC sort " ^ name)
      else
        (dicts_ref :=
           (Library.extend_dict ((key, parse), tydict), tmdict);
         cpc_proof_sort_symbols () :=
           HOLset.add (!(cpc_proof_sort_symbols ()), key))
    end

  type datatype_selector = {
    key: string,
    name: string,
    sort: raw_term
  }

  type datatype_constructor = {
    key: string,
    name: string,
    selectors: datatype_selector list
  }

  type datatype_declaration = {
    sort_key: string,
    sort_name: string,
    arity: int,
    params: string list,
    constructors: datatype_constructor list
  }

  fun all_chars predicate text =
    List.all predicate (String.explode text)

  fun valid_simple_symbol text =
    let
      fun letter c =
        (#"a" <= c andalso c <= #"z") orelse
        (#"A" <= c andalso c <= #"Z")
      fun initial c =
        letter c orelse List.exists (Lib.equal c)
          [#"~", #"!", #"@", #"$", #"%", #"^", #"&", #"*",
           #"_", #"-", #"+", #"=", #"<", #">", #".", #"?", #"/"]
    in
      String.size text > 0 andalso initial (String.sub (text, 0)) andalso
      all_chars (fn c => initial c orelse Char.isDigit c) text
    end

  fun datatype_symbol_using symbol_key where_ role token =
    let
      val key = symbol_key token
      val name = SmtLib_Parser.proof_symbol_text key
      val _ =
        case SmtLib_Parser.proof_quoted_symbol_token token of
          SOME _ => ()
        | NONE =>
            if valid_simple_symbol token andalso
               String.sub (token, 0) <> #":" then ()
            else raise ERR where_
              ("invalid " ^ role ^ " name '" ^ token ^ "'")
    in
      (key, name)
    end

  fun datatype_symbol where_ role token =
    datatype_symbol_using (cpc_symbol_key where_) where_ role token

  fun distinct_datatype_names where_ role names =
    let
      fun loop _ [] = ()
        | loop seen ((key, name) :: rest) =
            if set_member seen key then raise ERR where_
              ("duplicate " ^ role ^ " name " ^ name)
            else loop (HOLset.add (seen, key)) rest
    in
      loop (HOLset.empty String.compare) names
    end

  fun datatype_arity where_ name text =
    case Int.fromString text of
      SOME arity =>
        if arity >= 0 andalso all_chars Char.isDigit text andalso
           String.size text > 0 then arity
        else raise ERR where_
          ("datatype arity for '" ^ name ^ "' must be a natural numeral")
    | NONE => raise ERR where_
        ("datatype arity for '" ^ name ^ "' must be a natural numeral")

  fun parse_datatype_body_using symbol_key where_ sort_key sort_name arity body =
    let
      val (param_tokens, constructor_raws) =
        case body of
          RawList [RawAtom "par", RawList params, RawList constructors] =>
            (params, constructors)
        | RawList (RawAtom "par" :: _) => raise ERR where_
            "parametric datatype body must be (par (params) (constructors))"
        | RawList constructors => ([], constructors)
        | RawAtom _ => raise ERR where_ "datatype body must be parenthesized"
      fun parameter raw =
        case raw of
          RawAtom token => datatype_symbol_using symbol_key where_ "datatype parameter" token
        | RawList _ => raise ERR where_ "datatype parameter must be a symbol"
      val parameter_names = List.map parameter param_tokens
      val _ = distinct_datatype_names where_ "datatype parameter"
        parameter_names
      val _ =
        if List.length parameter_names = arity then ()
        else raise ERR where_
          ("datatype arity for '" ^ sort_name ^ "' is " ^
           Int.toString arity ^ " but its body has " ^
           Int.toString (List.length parameter_names) ^ " parameter(s)")
      fun selector raw : datatype_selector =
        case raw of
          RawList [RawAtom token, sort] =>
            let val (key, name) =
              datatype_symbol_using symbol_key where_ "datatype selector" token
            in {key = key, name = name, sort = sort} end
        | _ => raise ERR where_
            "datatype selector must have the form (name sort)"
      fun constructor raw : datatype_constructor =
        case raw of
          RawList (RawAtom token :: selector_raws) =>
            let
              val (key, name) =
                datatype_symbol_using symbol_key where_ "datatype constructor" token
              val selectors = List.map selector selector_raws
              val _ = distinct_datatype_names where_ "datatype selector"
                (List.map (fn ({key, name, ...}: datatype_selector) =>
                  (key, name)) selectors)
            in
              {key = key, name = name, selectors = selectors}
            end
        | _ => raise ERR where_
            "datatype constructor must be a nonempty parenthesized form"
      val _ = if List.null constructor_raws then
          raise ERR where_ "datatype constructor list must be nonempty"
        else ()
      val constructors = List.map constructor constructor_raws
      val _ = distinct_datatype_names where_ "datatype constructor"
        (List.map (fn ({key, name, ...}: datatype_constructor) =>
          (key, name)) constructors)
      val selector_names = List.concat (List.map
        (fn ({selectors, ...}: datatype_constructor) => List.map
          (fn ({key, name, ...}: datatype_selector) => (key, name))
          selectors) constructors)
      val _ = distinct_datatype_names where_ "datatype selector"
        selector_names
    in
      {sort_key = sort_key, sort_name = sort_name, arity = arity,
       params = List.map #1 parameter_names, constructors = constructors}
    end

  fun parse_datatype_body where_ sort_key sort_name arity body =
    parse_datatype_body_using (cpc_symbol_key where_)
      where_ sort_key sort_name arity body

  fun source_sort_type where_ tydict key arguments =
    let
      val candidates =
        case Redblackmap.peek (tydict, key) of
          SOME parsefns => parsefns
        | NONE => []
      fun first [] = raise ERR where_
            ("source datatype sort " ^
             SmtLib_Parser.proof_symbol_text key ^ " is unavailable")
        | first (parsefn :: rest) =
            (parsefn (SmtLib_Parser.proof_symbol_text key) [] arguments
             handle Feedback.HOL_ERR _ => first rest
                  | _ => first rest)
    in
      first candidates
    end

  fun validate_datatype_declarations_using
      (namespace : {reserved : string HOLset.set,
         source_terms : string HOLset.set, source_sorts : string HOLset.set,
         proof_terms : string HOLset.set, proof_sorts : string HOLset.set})
      dicts_ref declarations =
    let
      val (tydict, tmdict) = !dicts_ref
      val sort_names = List.map
        (fn ({sort_key, sort_name, ...}: datatype_declaration) =>
          (sort_key, sort_name)) declarations
      val _ = distinct_datatype_names "declare-datatypes" "datatype sort"
        sort_names
      val value_names = List.concat (List.map
        (fn ({constructors, ...}: datatype_declaration) =>
          List.concat (List.map
            (fn ({key, name, selectors}: datatype_constructor) =>
              (key, name) :: List.map
                (fn ({key, name, ...}: datatype_selector) => (key, name))
                selectors) constructors)) declarations)
      val _ = distinct_datatype_names "declare-datatypes"
        "datatype constructor/selector" value_names
      fun reject_sort ({sort_key, sort_name, arity, ...}:
          datatype_declaration) =
        if set_member (#reserved namespace) sort_key orelse
           set_member (#reserved namespace) sort_name then
          raise ERR "declare-datatypes"
            ("datatype may not shadow builtin sort " ^ sort_name)
        else if set_member (#proof_sorts namespace) sort_key then
          raise ERR "declare-datatypes"
            ("datatype sort conflicts with a proof declaration " ^ sort_name)
        else if not (set_member (#source_sorts namespace) sort_key) orelse
                not (sort_declaration_compatible tydict sort_key arity) then
          raise ERR "declare-datatypes"
            ("datatype sort is not identical to source sort " ^ sort_name)
        else ()
      val _ = List.app reject_sort declarations
      fun validate_one ({sort_key, sort_name, arity, params, constructors}:
          datatype_declaration) =
        let
          val param_tys = List.tabulate (arity, fn index =>
            Type.mk_vartype ("'cpc_datatype_param" ^ Int.toString index))
          val datatype_ty = source_sort_type "declare-datatypes" tydict
            sort_key param_tys
          val parameter_pairs = ListPair.zip (params, param_tys)
          fun add_parameter ((key, ty), dictionary) =
            let
              val name = SmtLib_Parser.proof_symbol_text key
              val _ =
                if set_member (#reserved namespace) key orelse
                   set_member (#reserved namespace) name orelse
                   set_member (#source_sorts namespace) key orelse
                   set_member (#proof_sorts namespace) key then
                  raise ERR "declare-datatypes"
                    ("datatype parameter shadows namespace symbol " ^ name)
                else ()
              fun parse _ indices arguments =
                if List.null indices andalso List.null arguments then ty
                else raise ERR "declare-datatypes"
                  ("datatype parameter " ^ name ^ " takes no arguments")
            in
              Library.extend_dict ((key, parse), dictionary)
            end
          val body_tydict = List.foldl add_parameter tydict parameter_pairs
          fun selector_type ({sort, ...}: datatype_selector) =
            let
              val (next, finished) = raw_token_stream sort
                (fn () => raise ERR "declare-datatypes"
                  "datatype selector sort ended unexpectedly")
              val ty = parse_cpc_type next body_tydict
              val _ = if finished () then () else
                raise ERR "declare-datatypes"
                  "datatype selector sort has trailing syntax"
            in
              ty
            end
          fun constructor_domains ty =
            case Lib.total Type.dom_rng ty of
              NONE => []
            | SOME (domain, range) =>
                domain :: constructor_domains range
          val source_constructor_templates =
            TypeBase.constructors_of datatype_ty
            handle Feedback.HOL_ERR holerr =>
              raise ERR "declare-datatypes"
                ("source sort " ^ sort_name ^
                 " has no TypeBase datatype mapping: " ^
                 Feedback.message_of holerr)
          val source_constructors =
            List.map (TypeBasePure.cinst datatype_ty)
              source_constructor_templates
          val _ =
            if List.length constructors = List.length source_constructors
            then ()
            else raise ERR "declare-datatypes"
              ("datatype " ^ sort_name ^
               " constructor set is not identical to source: expected " ^
               Int.toString (List.length source_constructors) ^
               ", declared " ^ Int.toString (List.length constructors))
          fun require_source_symbol role key name =
            if set_member (#reserved namespace) key orelse
               set_member (#reserved namespace) name then
              raise ERR "declare-datatypes"
                ("datatype " ^ role ^ " may not shadow builtin symbol " ^
                 name)
            else if set_member (#proof_terms namespace) key then
              raise ERR "declare-datatypes"
                ("datatype " ^ role ^
                 " conflicts with a proof declaration " ^ name)
            else if not (set_member (#source_terms namespace) key) then
              raise ERR "declare-datatypes"
                ("datatype " ^ role ^
                 " is not identical to source symbol " ^ name)
            else ()
          fun parse_source role key name arguments =
            let
              val _ = require_source_symbol role key name
            in
              SmtLib_Parser.apply_term tmdict key [] arguments
              handle Feedback.HOL_ERR holerr =>
                raise ERR "declare-datatypes"
                  ("datatype " ^ role ^
                   " is not identical to source symbol " ^ name ^ ": " ^
                   Feedback.message_of holerr)
            end
          fun map_constructor
              ({key, name, selectors}: datatype_constructor) =
            let
              val _ = require_source_symbol "constructor" key name
              val declared_selector_tys = List.map selector_type selectors
              fun exact_parser_result constructor =
                let
                  val domains = constructor_domains
                    (Term.type_of constructor)
                  val arguments = Lib.mapi
                    (fn index => fn ty => Term.mk_var
                      ("cpc_datatype_argument" ^ Int.toString index, ty))
                    domains
                  val expected = Term.list_mk_comb (constructor, arguments)
                  val parsed =
                    SOME (SmtLib_Parser.apply_term tmdict key [] arguments)
                    handle Feedback.HOL_ERR _ => NONE
                in
                  case parsed of
                    SOME result => Term.aconv result expected
                  | NONE => false
                end
              fun probes_as (template, candidate) =
                if exact_parser_result template orelse
                   exact_parser_result candidate
                then SOME candidate
                else NONE
              val mappings = List.mapPartial probes_as
                (ListPair.zip
                  (source_constructor_templates, source_constructors))
              val source_constructor =
                case mappings of
                  [candidate] => candidate
                | _ => raise ERR "declare-datatypes"
                    ("datatype constructor " ^ name ^
                     " does not have one exact source parser mapping in " ^
                     sort_name)
              val source_selector_tys =
                constructor_domains (Term.type_of source_constructor)
              val _ =
                if List.length selectors = List.length source_selector_tys
                then ()
                else raise ERR "declare-datatypes"
                  ("datatype constructor " ^ name ^
                   " selector count is not identical to source: expected " ^
                   Int.toString (List.length source_selector_tys) ^
                   ", declared " ^ Int.toString (List.length selectors))
              val _ =
                if ListPair.allEq (fn (declared, source) =>
                     Type.compare (declared, source) = EQUAL)
                     (declared_selector_tys, source_selector_tys)
                then ()
                else raise ERR "declare-datatypes"
                  ("datatype constructor " ^ name ^
                   " has selector types different from its source")
            in
              (source_constructor, selectors, source_selector_tys)
            end
          val mapped_constructors = List.map map_constructor constructors
          fun same_constructor left right = Term.same_const left right
          fun unique_mapped [] = true
            | unique_mapped ((constructor, _, _) :: rest) =
                not (List.exists (fn (other, _, _) =>
                  same_constructor constructor other) rest) andalso
                unique_mapped rest
          val _ =
            if unique_mapped mapped_constructors andalso
               List.all (fn source_constructor =>
                 List.exists (fn (mapped, _, _) =>
                   same_constructor source_constructor mapped)
                   mapped_constructors) source_constructors
            then ()
            else raise ERR "declare-datatypes"
              ("datatype " ^ sort_name ^
               " constructor set is not identical to source")
          val scrutinee = Term.mk_var
            ("cpc_datatype_scrutinee", datatype_ty)
          fun validate_selectors
              (constructor, selectors, source_selector_tys) =
            let
              fun validate (index,
                  ({key, name, ...}: datatype_selector), source_range) =
                let
                  val parsed = parse_source "selector" key name [scrutinee]
                  val expected =
                    SmtLib_Parser.canonical_datatype_selector_case
                      constructor index scrutinee
                in
                  if Type.compare (Term.type_of parsed, source_range) = EQUAL
                     andalso Term.aconv parsed expected then ()
                  else raise ERR "declare-datatypes"
                    ("datatype selector " ^ name ^
                     " is not identical to source constructor/field " ^
                     "association " ^ Int.toString index)
                end
              val indexed = ListPair.zip
                (List.tabulate (List.length selectors, Lib.I),
                 ListPair.zip (selectors, source_selector_tys))
            in
              List.app (fn (index, (selector, source_range)) =>
                validate (index, selector, source_range)) indexed
            end
        in
          List.app validate_selectors mapped_constructors
        end
    in
      List.app validate_one declarations
    end

  fun validate_datatype_declarations dicts_ref declarations =
    validate_datatype_declarations_using
      {reserved = !(cpc_reserved_symbols ()),
       source_terms = !(cpc_source_term_symbols ()),
       source_sorts = !(cpc_source_sort_symbols ()),
       proof_terms = !(cpc_proof_term_symbols ()),
       proof_sorts = !(cpc_proof_sort_symbols ())} dicts_ref declarations

  fun parse_declare_datatype_command dicts_ref get_token =
    let
      val marked_name = get_token ()
      val (sort_key, sort_name) =
        datatype_symbol "declare-datatype" "datatype sort" marked_name
      val body = read_raw_term get_token
      val _ = Library.expect_token ")" (get_token ())
      val arity =
        case body of
          RawList [RawAtom "par", RawList params, RawList _] =>
            List.length params
        | _ => 0
      val declaration = parse_datatype_body "declare-datatype"
        sort_key sort_name arity body
    in
      validate_datatype_declarations dicts_ref [declaration]
    end

  fun parse_declare_datatypes_command dicts_ref get_token =
    let
      val bindings_raw = read_raw_term get_token
      val bodies_raw = read_raw_term get_token
      val _ = Library.expect_token ")" (get_token ())
      val bindings =
        case bindings_raw of
          RawList [] => raise ERR "declare-datatypes"
            "datatype sort binding list must be nonempty"
        | RawList entries => entries
        | RawAtom _ => raise ERR "declare-datatypes"
            "datatype sort bindings must be parenthesized"
      val bodies =
        case bodies_raw of
          RawList [] => raise ERR "declare-datatypes"
            "datatype body list must be nonempty"
        | RawList entries => entries
        | RawAtom _ => raise ERR "declare-datatypes"
            "datatype bodies must be parenthesized"
      val _ = if List.length bindings = List.length bodies then () else
        raise ERR "declare-datatypes"
          "datatype sort and body lists have different lengths"
      fun binding raw =
        case raw of
          RawList [RawAtom token, RawAtom arity_text] =>
            let
              val (key, name) = datatype_symbol "declare-datatypes"
                "datatype sort" token
            in
              (key, name,
               datatype_arity "declare-datatypes" name arity_text)
            end
        | _ => raise ERR "declare-datatypes"
            "datatype sort binding must have the form (name arity)"
      fun declaration ((key, name, arity), body) =
        parse_datatype_body "declare-datatypes" key name arity body
      val declarations = List.map declaration
        (ListPair.zip (List.map binding bindings, bodies))
    in
      validate_datatype_declarations dicts_ref declarations
    end

  fun parse_paren_name_list get_token =
    let
      fun loop acc =
        case get_token () of
          ")" => List.rev acc
        | name => loop (name :: acc)
      val first = get_token ()
    in
      if first = "(" then loop [] else [first]
    end

  fun parse_premise_ids get_token =
    List.map (cpc_id_key "parse_step" "premise ID")
      (parse_paren_name_list get_token)

  (* A CPC definition is a term alias, not a HOL hypothesis.  Resolving it in
     the parser preserves sharing without granting the solver any theorem. *)
  (* Only terms whose normal form may be the empty bit-vector need a
     separately shared normalization. Other aliases elaborate in one pass. *)
  fun may_be_empty names (RawAtom token) =
        token = "@bv_empty" orelse
        Redblackmap.inDomain (names, provenance_key token)
    | may_be_empty names (RawList (RawAtom "!" :: body :: _)) =
        may_be_empty names body
    | may_be_empty names (RawList (RawAtom head :: operands)) =
        head = "@bv" orelse head = "concat" orelse
        head = "@from_bools" orelse head = "let" orelse
        (case operands of
           [operand] => (head = "@purify" orelse is_nary head) andalso
             may_be_empty names operand
         | _ => false)
    | may_be_empty _ _ = false

  fun bind_term_alias dicts_ref key (context : term_context) raw =
    let
      val normalized =
        if may_be_empty (#empty_vectors context) raw then
          SOME (suspend_term context
            (fn dicts => normalize_located_term dicts raw))
        else NONE
      val empty = Option.map
        (fn normal => fn () => is_raw_bv_empty (#1 (Susp.force normal)))
        normalized
      val located = suspend_term context (fn dicts =>
        let
          val body = case normalized of
              SOME raw => Susp.force raw
            | NONE => normalize_located_term dicts raw
          val result = intern_located (locate_normalized_term dicts body)
          val term = #term result
          val _ = if Term.is_var term then reserve_cpc_name term else ()
        in result end)
      fun parse token indices args =
        if null indices andalso null args then #term (Susp.force located)
        else SmtLib_Theories.decline ("<" ^ token ^ ">")
          "CPC definitions take no arguments"
      val (tydict, tmdict) = !dicts_ref
      val _ = dicts_ref :=
        (tydict, Library.extend_dict ((key, parse), tmdict))
      val _ = Option.app (fn test =>
        cpc_empty_vectors () := Redblackmap.insert
          (!(cpc_empty_vectors ()), key, test)) empty
    in
      record_definition key (Definition {raw = raw,
        value = TermAlias {located = located, empty = empty},
        context = context})
    end

  fun parse_define dicts_ref get_token =
    let
      val marked_name = get_token ()
      val key = cpc_symbol_key "parse_define" marked_name
      val name = cpc_symbol_name "parse_define" marked_name
      val _ =
        if set_member (!(cpc_reserved_symbols ())) key orelse
           set_member (!(cpc_reserved_symbols ())) name then
          raise ERR "parse_define"
            ("CPC definition may not shadow builtin symbol " ^ name)
        else if set_member (!(cpc_proof_term_symbols ())) key then
          raise ERR "parse_define"
            ("duplicate CPC declaration or definition of symbol " ^ name)
        else if set_member (!(cpc_source_term_symbols ())) key orelse
                Option.isSome (Redblackmap.peek (#2 (!dicts_ref), key)) then
          raise ERR "parse_define"
            ("CPC definition may not redefine source symbol " ^ name)
        else ()
      (* Most CPC definitions use SMT-LIB's ``()`` binder list, but cvc5
         also emits proof-local aliases without that list (notably for its
         @list bookkeeping values).  Both forms are nullary definitions. *)
      val definition_start = get_token ()
      val first =
        if definition_start = "(" then
          let val close = get_token () in
            if close = ")" then get_token ()
            else raise ERR "parse_define"
              "CPC parameterized definitions are unsupported"
          end
        else definition_start
      val raw =
        if first = "@list" then
          (* An unparenthesized list marker carries opaque metadata. *)
          (skip_sexp get_token; RawAtom first)
        else
          let
            val term = read_raw_term
              (Library.undo_look_ahead [first] get_token)
            val _ = Library.expect_token ")" (get_token ())
          in term end
      fun list_terms entries dicts =
        List.map (fn entry => intern_located (parse_argument dicts
          (Lib.fst (raw_token_stream entry (fn () =>
            raise ERR "parse_define" "incomplete CPC list element")))))
          entries
      val context = term_context dicts_ref
      fun record value =
        record_definition key (Definition
          {raw = raw, value = value, context = context})
      val _ =
        case raw of
          RawAtom "@list" => record ListMetadata
        | RawList (RawAtom "@list" :: entries) =>
            record (ListAlias (suspend_term context (list_terms entries)))
        | RawAtom alias =>
            (case lookup_definition alias of
               SOME (Definition {value = value as ListAlias _, ...}) =>
                 record value
             | _ => bind_term_alias dicts_ref key context raw)
        | _ => bind_term_alias dicts_ref key context raw
      val _ = cpc_proof_term_symbols () :=
        HOLset.add (!(cpc_proof_term_symbols ()), key)
    in
      ()
    end

  fun duplicate_id id known_ids =
    HOLset.member (!known_ids, id)

  fun ensure_fresh_id where_ id known_ids =
    if duplicate_id id known_ids then
      raise ERR where_ ("duplicate CPC command ID " ^ id)
    else ()

  fun require_known_premise id known_ids premise =
    if HOLset.member (!known_ids, premise) then ()
    else raise ERR "parse_step"
      ("unknown premise ID '" ^ premise ^ "' in CPC step " ^ id)

  fun parse_step dicts_ref version known_ids
      pop_scope id get_token =
    let
      val first = get_token ()
      (* Buffer the printed conclusion before reading the rule name.
         Replay elaborates it when a handler needs it or declines. *)
      val (raw_conclusion, attr) =
        if first = ":rule" then (NONE, first)
        else
          (SOME (if first = "(" then read_raw_term
             (Library.undo_look_ahead [first] get_token)
           else if first = ")" then raise ERR "parse_step" "expected :rule"
           else RawAtom first), get_token ())
      val _ = if attr = ":rule" then () else
        raise ERR "parse_step" "expected :rule"
      val rule_token = get_token ()
      val rule_name =
        case SmtLib_Parser.proof_quoted_symbol_token rule_token of
          SOME name => name
        | NONE =>
            if cpc_simple_symbol rule_token then rule_token
            else raise ERR "parse_step" "expected a CPC rule name"
      val rule =
        case lookup_rule version rule_name of
          SOME rule => rule
        | NONE =>
            if Option.isSome raw_conclusion then
              mk_rule ProofRule (rule_name, HStepProve)
            else raise ERR "parse_step"
              (registry_lookup_failure version rule_name)
      val stated_only = #replay_handler rule = HStepProve andalso
        Option.isSome raw_conclusion
      fun argument_value () =
        case get_token () of
          "(" => skip_sexp get_token
        | ")" => raise ERR "parse_step" "missing CPC step attribute value"
        | token =>
            if String.isPrefix ":" token then
              raise ERR "parse_step" "missing CPC step attribute value"
            else ()
      val printed_conclusion =
        Option.map (fn raw => suspend_term (term_context dicts_ref)
          (fn dicts => Profile.profile "CPC(parse:printed_conclusion)"
            (intern_located o elaborate_located_term dicts) raw))
          raw_conclusion
      val is_rewrite = CPC_RareInstance.is_rule rule_name
      val rewrite_args = ref ([] : CPC_RareInstance.raw_term list)
      val args_error = ref (NONE : string option)
      (* A rewrite without a printed conclusion states its rule instance. *)
      fun rule_instance () =
        if Option.isSome printed_conclusion orelse not is_rewrite then NONE
        else
          let
            val entries = !rewrite_args
            val context = term_context dicts_ref
            fun build dicts =
              let
                val next = ref 0
                (* A control character keeps these operand names private
                   to the instance. The ordinary term reader shares their
                   values and source trees just as for printed aliases. *)
                fun bind scope raw =
                  let
                    val key = "\001CPCOperand:" ^ Int.toString (!next)
                    val _ = next := !next + 1
                    val _ = bind_term_alias dicts key scope raw
                  in RawAtom key end
                val raw = CPC_RareInstance.conclusion
                  (lookup_raw_definition bind context) rule_name entries
              in intern_located (elaborate_located_term dicts raw) end
              handle Feedback.HOL_ERR holerr =>
                raise ERR "parse_step"
                  ("could not build the conclusion of CPC step " ^ id ^
                   " (rule " ^ rule_name ^ "): " ^
                   Feedback.message_of holerr)
          in SOME (suspend_term context build) end
      (* The arguments of a step, from the tokens after their "(". *)
      fun parse_args get_token =
        let
          fun resolution_args () =
            let
              val first = get_token ()
            in
              if first = ")" then []
              else
                let
                  (* ProofRule::RESOLUTION is annotated with the
                     polarity of its pivot in the first premise and the
                     pivot itself.  These are required to reconstruct
                     the (otherwise omitted) resolvent. *)
                  val polarity = parse_located_term dicts_ref
                    (Library.undo_look_ahead [first] get_token)
                  val pivot = parse_located_term dicts_ref get_token
                  val _ = Library.expect_token ")" (get_token ())
                in [polarity, pivot] end
            end
          fun parse_list_after_open () =
            let
              fun entries acc =
                let val token = get_token () in
                  if token = ")" then List.rev acc
                  else entries (parse_located_term dicts_ref
                    (Library.undo_look_ahead [token] get_token) :: acc)
                end
            in entries [] end
          fun parse_list token =
            if token = "(" then
              let
                val _ = Library.expect_token "@list" (get_token ())
              in parse_list_after_open () end
            else
              case lookup_located_cpc_list token of
                SOME terms => terms
              | NONE => raise ERR "parse_step"
                  ("undefined CPC resolution @list alias " ^ token)
          fun chain_resolution_args () =
            let
              val polarities = parse_list (get_token ())
              val pivots = parse_list (get_token ())
              val _ = Library.expect_token ")" (get_token ())
              val _ = if List.length polarities = List.length pivots
                then () else raise ERR "parse_step"
                  "CPC chain_resolution annotation lengths differ"
            in polarities @ pivots end
          fun macro_resolution_args () =
            let
              val first = get_token ()
            in
              if first = ")" then []
              else
                let
                  val target = parse_located_term dicts_ref
                    (Library.undo_look_ahead [first] get_token)
                  val next = get_token ()
                in
                  if next = ")" then [target]
                  else
                    let
                      val polarities = parse_list next
                      val pivots = parse_list (get_token ())
                      val _ = Library.expect_token ")" (get_token ())
                      val _ = if List.length polarities = List.length pivots
                        then () else raise ERR "parse_step"
                          "CPC macro resolution annotation lengths differ"
                    in target :: polarities @ pivots end
                end
            end
          fun index () =
            let
              val token = get_token ()
              fun malformed () = raise ERR "parse_step"
                ("expected a nonnegative numeral index for " ^ rule_name)
              val value =
                if token <> "" andalso CharVector.all Char.isDigit token then
                  Arbint.fromNat (Arbnum.fromString token)
                else if cpc_simple_symbol token orelse
                  Option.isSome (SmtLib_Parser.proof_quoted_symbol_token token)
                then
                  let val term = parse_term dicts_ref
                    (Library.undo_look_ahead [token] get_token)
                  in
                    if intSyntax.is_int_literal term then
                      intSyntax.int_of_term term
                    else malformed ()
                  end
                else malformed ()
              val _ = if Arbint.< (value, Arbint.zero) then malformed () else ()
              val _ = Library.expect_token ")" (get_token ())
            in
              unavailable_term ("CPC " ^ rule_name ^ " index metadata")
                (intSyntax.term_of_int value)
            end
          fun connective_index () =
            let val connective = parse_located_term dicts_ref get_token
            in [connective, index ()] end
          fun exists_elim_args () =
            let
              val equality = parse_located_term dicts_ref get_token
              val _ = Library.expect_token ")" (get_token ())
            in
              case #provenance equality of
                EqualityProvenance (BinderBlockProvenance ("exists", _, _),
                    _) => [equality]
              | _ => raise ERR "parse_step"
                  "expected an equality with an existential for exists-elim"
            end
          (* Some rules take a sort as an argument, e.g. [(Seq Int)].
             It is proof metadata, not a HOL term; keep it only as a
             variable [@cpc.sort] of that type. *)
          fun names_sort name =
            let
              val (tydict, tmdict) = !dicts_ref
              val key = quoted_symbol_key name
            in
              Option.isSome (Redblackmap.peek (tydict, key)) andalso
              not (Option.isSome (Redblackmap.peek (tmdict, key)))
            end
          fun sort_argument tokens =
            unavailable_term "CPC sort argument" (Term.mk_var
              ("@cpc.sort", parse_cpc_type
                 (Library.undo_look_ahead tokens get_token)
                 (#1 (!dicts_ref))))
            handle Feedback.HOL_ERR holerr =>
              raise ERR "parse_step"
                ("could not parse a sort argument of CPC step " ^ id ^
                 " (rule " ^ rule_name ^ "): " ^
                 Feedback.message_of holerr)
          fun term_argument tokens =
            (if #replay_handler rule = HArithReduction then
               parse_reduction_argument else parse_argument) dicts_ref
              (Library.undo_look_ahead tokens get_token)
            handle Feedback.HOL_ERR holerr =>
              raise ERR "parse_step"
                ("could not parse :args for CPC step " ^ id ^
                 " (rule " ^ rule_name ^ "): " ^
                 Feedback.message_of holerr)
          fun compound_argument head =
            if head = "_" then
              let
                val name = get_token ()
                val tokens = ["(", head, name]
              in
                if names_sort name then sort_argument tokens
                else term_argument tokens
              end
            else if names_sort head then sort_argument ["(", head]
            else term_argument ["(", head]
          fun atom_argument token =
            if names_sort token then sort_argument [token]
            else term_argument [token]
          fun terms acc =
            let val token = get_token () in
              if token = ")" then List.rev acc
              else if token = "(" then
                let val head = get_token () in
                  if head = "@list" then
                    (* Lists in CPC arguments carry a homogeneous
                       sequence of object terms (not a HOL list term).
                       Flatten them for handlers such as instantiate. *)
                    terms (List.revAppend
                      (List.map (unavailable_term
                        "expanded CPC argument-list syntax")
                        (list_terms []), acc))
                  else terms (compound_argument head :: acc)
                end
              else
                (case lookup_cpc_list token of
                   SOME listed_terms =>
                     terms (List.revAppend
                       (List.map (unavailable_term
                         "expanded CPC argument-list alias") listed_terms,
                        acc))
                 | NONE => terms (atom_argument token :: acc))
            end
          and list_terms acc =
            let val token = get_token () in
              if token = ")" then List.rev acc
              else list_terms (parse_list_element dicts_ref
                (Library.undo_look_ahead [token] get_token) :: acc)
            end
          (* An empty bit-vector adds nothing to a list of operands. *)
          fun cpc_list_term elements =
            case List.filter (not o Term.aconv empty_cpc_list) elements of
              (operands as first :: rest) =>
                let
                  val element_type = Term.type_of first
                  val _ = List.all (fn term =>
                      Type.compare (Term.type_of term, element_type) =
                        EQUAL) rest orelse
                    raise ERR "parse_step"
                      ("CPC structured list has mixed element types in " ^
                       "step " ^ id ^ " (rule " ^ rule_name ^ ")")
                in
                  listSyntax.mk_list (operands, element_type)
                end
            | [] => empty_cpc_list
          fun structured_terms acc =
            let val token = get_token () in
              if token = ")" then List.rev acc
              else if token = "(" then
                let val head = get_token () in
                  if head = "@list" then
                    structured_terms
                      (unavailable_term "CPC structured-list metadata"
                        (cpc_list_term (list_terms [])) :: acc)
                  else structured_terms (compound_argument head :: acc)
                end
              else
                (case lookup_cpc_list token of
                   SOME listed_terms => structured_terms
                     (unavailable_term "CPC structured-list alias"
                       (cpc_list_term listed_terms) :: acc)
                 | NONE =>
                     structured_terms (atom_argument token :: acc))
            end
          val handler = #replay_handler rule
        in
          if handler = CPC_Proof.HCoreLaw CPC_Proof.ExistsStringLength then
            let
              val sort = sort_argument []
              val n = parse_located_term dicts_ref get_token
              val identifier = parse_located_term dicts_ref get_token
              val _ = Library.expect_token ")" (get_token ())
            in [sort, n, identifier] end
          else if rule_name = "resolution" then
            resolution_args ()
          else if rule_name = "chain_resolution" then
            chain_resolution_args ()
          else if handler = CPC_Proof.HResolution then
            (* Macro/chain resolution gives its result clause first;
               the remaining arguments only describe its pivots. *)
            macro_resolution_args ()
          else if handler = CPC_Proof.HAndElim orelse
                  handler = CPC_Proof.HNotOrElim then
            [index ()]
          else if handler = CPC_Proof.HExistsElim then
            exists_elim_args ()
          else if rule_name = "cnf_and_pos" orelse rule_name = "cnf_or_neg" then
            connective_index ()
          else if handler = CPC_Proof.HSplit then
            (* Preserve list arguments and aliases as HOL list wrappers
               so the replay contract can check their type and arity. *)
            structured_terms []
          else
            terms []
        end
      (* The instance of a rewrite rule is built from the arguments as they
         are written.  A handler of the rule reads them as terms, and does
         without those that are not. *)
      fun rewrite_step_args () =
        let
          val raw = read_raw_term get_token
          val _ =
            case raw of
              RawList entries => rewrite_args := entries
            | RawAtom _ => raise ERR "parse_step"
                ("expected parenthesized :args in CPC step " ^ id)
          val next = Lib.fst (raw_token_stream raw
            (fn () => raise ERR "parse_step"
              "internal CPC argument token stream exhausted"))
          val _ = next ()
        in
          if #replay_handler rule = CPC_Proof.HStepProve then []
          else
            parse_args next
            handle Feedback.HOL_ERR holerr =>
              (args_error := SOME (Feedback.message_of holerr); [])
        end
      fun attrs seen_premises seen_args premises args =
        case get_token () of
          ")" => {id = id,
                   pop_scope = pop_scope,
                   conclusion = printed_conclusion,
                   instance = rule_instance (),
                   rule = rule, premises = premises,
                   args = List.map intern_located args,
                   args_error = !args_error}
        | ":premises" =>
            if seen_premises then raise ERR "parse_step"
              ("duplicate :premises in CPC step " ^ id)
            else
              let
                val premises = parse_premise_ids get_token
                val _ = List.app
                  (require_known_premise id known_ids) premises
              in
                attrs true seen_args premises args
              end
        | ":args" =>
            if seen_args then raise ERR "parse_step"
              ("duplicate :args in CPC step " ^ id)
            else if stated_only then
              (Library.expect_token "(" (get_token ());
               skip_sexp get_token;
               attrs seen_premises true premises args)
            else if is_rewrite then
              attrs seen_premises true premises (rewrite_step_args ())
            else
              let val _ = Library.expect_token "(" (get_token ()) in
                attrs seen_premises true premises (parse_args get_token)
              end
        | attribute =>
            if stated_only andalso attribute <> ":rule" andalso
               String.isPrefix ":" attribute then
              (argument_value (); attrs seen_premises seen_args premises args)
            else raise ERR "parse_step"
              ("unknown CPC step attribute " ^ attribute ^
               " in cvc5 version " ^ version)
      in
      attrs false false [] []
    end

  datatype command_signature =
      RecordedTokens of string list
    | NormalizedTokens of string list

  fun register_command_signature seen_steps kind id reversed_tokens =
    let
      fun normalize recorded =
        let
          fun normal acc [] = List.rev acc
            | normal acc (":premises" :: "(" :: rest) =
                premises ("(" :: ":premises" :: acc) rest
            | normal acc (token :: rest) = normal (token :: acc) rest
          and premises acc [] = List.rev acc
            | premises acc (")" :: rest) = normal (")" :: acc) rest
            | premises acc (_ :: rest) =
                premises ("@premise" :: acc) rest
        in normal [] (List.rev recorded) end
      fun duplicate () =
        raise ERR "parse_commands" ("duplicate CPC command ID " ^ id)
      fun check known =
        if ListPair.allEq (op =) (normalize reversed_tokens, known) then ()
        else duplicate ()
    in
      case Redblackmap.peek (!seen_steps, id) of
        (* Share the recorder's list until an ID is actually reused. *)
        NONE => seen_steps := Redblackmap.insert
          (!seen_steps, id, (kind, RecordedTokens reversed_tokens))
      | SOME (known_kind, known) =>
          if kind <> known_kind then duplicate ()
          else case known of
              NormalizedTokens tokens => check tokens
            | RecordedTokens recorded =>
                let val tokens = normalize recorded
                    val _ = check tokens
                in seen_steps := Redblackmap.insert
                  (!seen_steps, id, (kind, NormalizedTokens tokens))
                end
    end

  fun command_tokens seen scoped kind id next =
    (* A top-level ID remains live through every subsequent scope. Only
       record it if it must match an earlier definition in a closed scope. *)
    if scoped orelse Redblackmap.inDomain (!seen, id) then
      let
        val consumed = ref []
        fun record () =
          let val token = next ()
          in consumed := token :: !consumed; token end
        fun check () = register_command_signature seen kind id (!consumed)
      in (record, check) end
    else (next, fn () => ())

  fun parse_commands dicts_ref version known_ids scope_snapshots
      seen_steps get_token stop acc =
    let
      fun add_id id = known_ids := HOLset.add (!known_ids, id)
      fun recurse acc =
        parse_commands dicts_ref version known_ids scope_snapshots
          seen_steps get_token stop acc
      fun parse_checked_step kind =
        let
          val id = cpc_id_key "parse_step" "command ID" (get_token ())
          val _ = ensure_fresh_id "parse_step" id known_ids
          val (next, check) = command_tokens seen_steps
            (not (null (!scope_snapshots))) kind id get_token
          val result =
            parse_step dicts_ref version known_ids
              (kind = "step-pop") id next
          val _ = check ()
        in
          result
        end
      fun close_scope id =
        case !scope_snapshots of
          previous :: rest =>
            (known_ids := previous;
             scope_snapshots := rest;
             ensure_fresh_id "parse_commands" id known_ids;
             add_id id)
        | [] => raise ERR "parse_commands"
            ("step-pop without matching assume-push in CPC step " ^ id)
      val token =
        (SOME (get_token ()))
        handle SmtLib_Parser.CPCProofEOF => NONE
    in
      case token of
        NONE =>
          if stop then raise ERR "parse_commands"
            "unexpected end of nested CPC wrapper"
          else List.rev acc
      | SOME ")" =>
          if stop then List.rev acc
          else raise ERR "parse_commands"
            "unexpected closing delimiter at CPC top level"
      | SOME "(" =>
          let val head = get_token () in
            case head of
              "(" => raise ERR "parse_commands"
                "nested or second CPC proof wrapper is not permitted"
            | other =>
                if not stop then raise ERR "parse_commands"
                  "CPC command found outside a proof wrapper"
                else
                  case other of
                    "declare-const" =>
                      (parse_or_keep_term_declaration parse_declare_const
                         dicts_ref get_token;
                       recurse acc)
                  | "declare-fun" =>
                      (parse_or_keep_term_declaration parse_declare_fun
                         dicts_ref get_token;
                       recurse acc)
                  | "declare-sort" =>
                      (parse_or_keep_sort_declaration dicts_ref get_token;
                       recurse acc)
                  | "declare-datatype" =>
                      (parse_declare_datatype_command dicts_ref get_token;
                       recurse acc)
                  | "declare-datatypes" =>
                      (parse_declare_datatypes_command dicts_ref get_token;
                       recurse acc)
                  | "define" =>
                      (parse_define dicts_ref get_token;
                       recurse acc)
                  | "assume" =>
                      let
                        val id = cpc_id_key "parse_commands" "command ID"
                          (get_token ())
                        val _ = ensure_fresh_id "parse_commands" id known_ids
                        val tm = parse_located_term dicts_ref get_token
                        val _ = Library.expect_token ")" (get_token ())
                        val command = ASSUME (id, tm)
                        val _ = add_id id
                      in
                        recurse (command :: acc)
                      end
                  | "assume-push" =>
                      let
                        val id = cpc_id_key "parse_commands" "command ID"
                          (get_token ())
                        val _ = ensure_fresh_id "parse_commands" id known_ids
                        val tm = parse_located_term dicts_ref get_token
                        val _ = Library.expect_token ")" (get_token ())
                        val command = ASSUME_PUSH (id, tm)
                        val _ = scope_snapshots :=
                          !known_ids :: !scope_snapshots
                        val _ = add_id id
                      in
                        recurse (command :: acc)
                      end
                  | "step" =>
                      let
                        val step = parse_checked_step "step"
                        val _ = add_id (#id step)
                      in
                        recurse (STEP step :: acc)
                      end
                  | "step-pop" =>
                      let
                        val step = parse_checked_step "step-pop"
                        val _ = close_scope (#id step)
                      in
                        recurse (STEP step :: acc)
                      end
                  | _ => raise ERR "parse_commands"
                      ("unknown CPC construct " ^ other ^
                       " in cvc5 version " ^ version)
          end
      | SOME other => raise ERR "parse_commands"
          ("unexpected CPC token '" ^
           SmtLib_Parser.proof_symbol_text other ^ "'")
    end
in
  val raw_token_stream = raw_token_stream
  val intern_cpc_term = intern_cpc_term
  val intern_cpc_shell = intern_cpc_shell
  val with_cpc_shell_scope = with_cpc_shell_scope
  val cpc_indexed_term_registry = cpc_indexed_term_registry
  val with_cpc_deindexed_entries = with_cpc_deindexed_entries
  val cpc_re_unfold_pos_decomposition = cpc_re_unfold_pos_decomposition
  val cpc_re_unfold_pos_regexps = cpc_re_unfold_pos_regexps
  val cpc_re_unfold_pos_component = cpc_re_unfold_pos_component
  type cpc_fp_private_binding = cpc_fp_private_binding
  val cpc_fp_private_bindings = cpc_fp_private_bindings
  val with_cpc_fp_private_source_terms = with_cpc_fp_private_source_terms
  val is_cpc_fp_private_marker = is_cpc_fp_private_marker
  val cpc_fp_private_markers_registered = cpc_fp_private_markers_registered
  val cpc_fp_private_unbound_markers = cpc_fp_private_unbound_markers

  (* Proof-command syntax: never available as a source or proof symbol. *)
  val cpc_command_syntax_names =
    cpc_term_syntax_names @
    ["declare-const", "declare-fun", "declare-sort", "declare-datatype",
     "declare-datatypes", "define", "assume", "assume-push", "step",
     "step-pop"]

local
  val legacy_reserved_symbols =
    let
      val (all_tydict, all_tmdict) = SmtLib_Logics.parsedicts_of_logic "ALL"
      val (sorts, terms) = with_cpc_literals
        (all_tydict, Library.union_dict all_tmdict
          SmtLib_Theories.CVC5_Seq.tmdict)
      fun add_key (key, _, set) = HOLset.add (set, key)
      val syntax = HOLset.addList (HOLset.empty String.compare,
        cpc_command_syntax_names)
    in
      Redblackmap.foldl add_key (Redblackmap.foldl add_key syntax sorts) terms
    end

  fun parse_stream_impl (dicts : dicts) version instream : proof =
    let
      (* Resolve once, here: everything downstream -- rule lookup, gating and
         diagnostics -- then works with a tested version. *)
      val version = resolve_version version
      val _ = cpc_fp_private_buckets () := SOME (Redblackmap.mkDict Int.compare)
      val _ = reset_term_intern ()
      val _ = cpc_reserved_symbols () := legacy_reserved_symbols
      fun source_keys dictionary = Redblackmap.foldl
        (fn (key, _, set) =>
          if set_member legacy_reserved_symbols key then set
          else HOLset.add (set, key))
        (HOLset.empty String.compare) dictionary
      val _ = cpc_source_sort_symbols () := source_keys (#1 dicts)
      val _ = cpc_source_term_symbols () := source_keys (#2 dicts)
      val known_ids = ref (HOLset.empty String.compare)
      val scope_snapshots = ref ([] : string HOLset.set list)
      val seen_steps = ref (Redblackmap.mkDict String.compare)
      (* CPC conclusions and arguments can contain SMT-LIB string literals.
         Preserve token kind and apply cvc5's proof lexical policy. *)
      val get_token =
        SmtLib_Parser.make_cpc_proof_stream_tokenizer instream
      val _ =
        (Library.expect_token "(" (get_token ()))
        handle SmtLib_Parser.CPCProofEOF =>
          raise ERR "parse_stream_with_version"
            "unexpected end before CPC proof wrapper"
      val commands =
        parse_commands (ref (with_cpc_literals dicts)) version known_ids
          scope_snapshots seen_steps get_token true []
        handle SmtLib_Parser.CPCProofEOF =>
          raise ERR "parse_stream_with_version"
            "unexpected end of CPC proof wrapper"
      val _ = List.null (!scope_snapshots) orelse
        raise ERR "parse_stream_with_version"
          "unclosed assume-push scope at end of CPC proof wrapper"
      val trailing =
        (SOME (get_token ()))
        handle SmtLib_Parser.CPCProofEOF => NONE
      val _ =
        case trailing of
          NONE => ()
        | SOME token => raise ERR "parse_stream_with_version"
            ("second CPC proof wrapper or trailing token '" ^
             SmtLib_Parser.proof_symbol_text token ^ "'")
      val intern = !(cpc_term_intern ())
      val context = ref (save_parse_state ())
      fun with_context replay =
        with_cpc_intern_state (fn _ => fn () =>
          (cpc_term_intern () := intern;
           cpc_shell_parents () := [];
           with_parse_context context replay ())) ()
    in
      {commands = commands, cvc_version = version, with_context = with_context}
    end

in
  (* Inspect the small saved template and earlier heads before restoring
     them below its native abstractions. *)
  fun closure_parts term =
    if Term.is_abs term then
      Option.map (fn ({body, heads, ...} : closure) =>
        body :: List.map #residue heads)
        (SmtPointerTable.lookup (!(cpc_closed_functions ())) term)
    else NONE

  val cpc_forall_block_size = cpc_forall_block_size
  val cpc_skolem_block_sizes = cpc_skolem_block_sizes
  val cpc_forall_depth = cpc_forall_depth
  val cpc_skolemization = cpc_skolemization
  val same_cpc_term = same_cpc_term
  val open_binder = open_binder
  val is_binder = is_binder
  val bind_equality = bind_equality
  val alpha_equivalence = alpha_equivalence
  val restore_binder_views = restore_binder_views
  val contains_compact = contains_compact
  val binder_view = binder_view
  val specialize_cpc = specialize_cpc
  val finish_ordinary_specialization = finish_ordinary_specialization
  val beta_cpc = beta_cpc
  val beta_cpc_depth = beta_cpc_depth
  val align_cpc_binders = align_cpc_binders
  val abstract_binder_parts = abstract_binder_parts
  val abstract_binder_data = abstract_binder_data
  val align_projected_binders = align_projected_binders

  fun with_cpc_checked_post_scope action =
    with_cpc_intern_state (fn _ => action)

  (* The dictionaries that the terms of a proof are parsed with. *)
  fun proof_term_dictionaries dicts = with_cpc_literals dicts

  fun parse_parameter dicts parameter =
    #term (elaborate_located_term (ref dicts) (RawAtom parameter))

  (* What the parser makes of the operator [name], with [parameters],
     applied to [operands]. *)
  fun parse_application (tydict, tmdict) name parameters operands =
    let
      val holes = List.tabulate (List.length operands,
        fn index => "@operand" ^ Int.toString index)
      val tmdict = ListPair.foldl
        (fn (hole, operand, dict) => Library.extend_dict
           ((hole, SmtLib_Theories.K_zero_zero operand), dict))
        tmdict (holes, operands)
    in
      #term (elaborate_located_term (ref (tydict, tmdict))
        (RawList (RawAtom name :: List.map RawAtom (parameters @ holes))))
    end

  fun parse_stream_with_version dicts version instream =
    let
      val restore = save_parse_state ()
      fun parse () =
        (clear_parse_tables ();
         cpc_shell_parents () := [];
         parse_stream_impl dicts version instream)
    in Portable.finally restore
      (with_cpc_intern_state (fn _ => parse)) () end
end

end

end
