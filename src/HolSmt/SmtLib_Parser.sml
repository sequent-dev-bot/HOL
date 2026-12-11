(* Copyright (c) 2010-2011 Tjark Weber. All rights reserved. *)

(* Parsing of SMT-LIB 2 benchmarks *)

structure SmtLib_Parser =
struct

  exception CPCProofEOF
  exception ProofEOF

  type 'a parse_fn = string -> Term.term list -> 'a list -> 'a

  type 'a dict = (string, 'a parse_fn list) Redblackmap.dict

  type dicts = Type.hol_type dict * Term.term dict

  type bindings = (string * Term.term * Term.term) list

  type source_pos = {line: int, column: int, offset: int}

  datatype source_span =
    SourceSpan of {start: source_pos, stop: source_pos}

  datatype 'a located =
    Located of {loc: source_span, node: 'a}

  datatype sexp_ast =
      SexpAtom of string
    | SexpList of sexp_ast located list

  datatype sort_ast =
      SortIdentifier of string
    | SortIndexed of string located * string located list
    | SortApply of string located * sort_ast located list

  datatype term_ast =
      TermIdentifier of string
    | TermString of string
    | TermIndexed of string located * term_ast located list
    | TermApply of term_ast located * term_ast located list
    | TermApplyOperator of string located * term_ast located *
        term_ast located list
    | TermAscribed of term_ast located * sort_ast located
    | TermLet of (string located * term_ast located) list * term_ast located
    | TermMatch of term_ast located * match_case_ast located list
    | TermForall of sorted_var_ast located list * term_ast located
    | TermExists of sorted_var_ast located list * term_ast located
    | TermLambda of sorted_var_ast located list * term_ast located
    | TermAnnotated of term_ast located * sexp_ast located list
  and match_pattern_ast =
      MatchPatternAtom of string located
    | MatchPatternConstructor of string located * string located list
  and match_case_ast =
      MatchCase of match_pattern_ast located * term_ast located
  and sorted_var_ast =
      SortedVar of string located * sort_ast located

  datatype datatype_selector_ast =
      DatatypeSelector of string located * sort_ast located

  datatype datatype_tester_ast =
      DatatypeTester of string located

  datatype datatype_constructor_ast =
      DatatypeConstructor of string located * datatype_tester_ast located *
        datatype_selector_ast located list

  datatype datatype_decl_ast =
      DatatypeDecl of string located list * datatype_constructor_ast located list

  datatype datatype_binding_ast =
      DatatypeBinding of string located * string located

  datatype function_signature_ast =
      FunctionSignature of string located * sorted_var_ast located list *
        sort_ast located

  datatype command_ast =
      CmdSetInfo of sexp_ast located list
    | CmdSetOption of sexp_ast located list
    | CmdSetLogic of string located
    | CmdGetInfo of string located
    | CmdGetOption of string located
    | CmdDeclareSort of string located * string located
    | CmdDefineSort of string located * string located list * sort_ast located
    | CmdDeclareConst of string located * sort_ast located
    | CmdDeclareFun of string located * sort_ast located list * sort_ast located
    | CmdDefineConst of string located * sort_ast located * term_ast located
    | CmdDefineFun of string located * sorted_var_ast located list *
        sort_ast located * term_ast located
    | CmdDefineFunRec of string located * sorted_var_ast located list *
        sort_ast located * term_ast located
    | CmdDefineFunsRec of function_signature_ast located list *
        term_ast located list
    | CmdDeclareDatatype of string located * datatype_decl_ast located
    | CmdDeclareDatatypes of datatype_binding_ast located list *
        datatype_decl_ast located list
    | CmdAssert of term_ast located
    | CmdPush of string located option
    | CmdPop of string located option
    | CmdReset
    | CmdResetAssertions
    | CmdCheckSat
    | CmdCheckSatAssuming of term_ast located list
    | CmdGetProof
    | CmdGetUnsatAssumptions
    | CmdGetUnsatCore
    | CmdGetModel
    | CmdGetValue of term_ast located list
    | CmdGetAssignment
    | CmdGetAssertions
    | CmdEcho of string located
    | CmdExit
    | CmdUnknown of string located * sexp_ast located list

  type script_ast = command_ast located list

  type typecheck_options = {
    dict_logic : string option,
    solver : string option,
    elaborate_datatypes : bool
  }

  type datatype_type_entry = {
    smt_name : string,
    hol_type : Type.hol_type
  }

  type datatype_constructor_entry = {
    smt_name : string,
    hol_name : string,
    term : Term.term
  }

  type datatype_selector_entry = {
    smt_name : string,
    constructor : string,
    domain : Type.hol_type,
    range : Type.hol_type
  }

  type datatype_elaboration_result = {
    types : datatype_type_entry list,
    constructors : datatype_constructor_entry list,
    selectors : datatype_selector_entry list,
    mk_selector_case : {
      selector : string,
      constructor : string,
      scrutinee : Term.term
    } -> Term.term,
    mk_tester_case : {
      constructor : string,
      scrutinee : Term.term
    } -> Term.term
  }

  type datatype_elaborator = {
    define_datatype : string located * datatype_decl_ast located ->
      datatype_elaboration_result,
    define_datatypes : datatype_binding_ast located list *
      datatype_decl_ast located list -> datatype_elaboration_result
  }

  type parser_cfg = {
    mk_let_bindings: dicts * bindings -> Term.term dict,
    mk_let: bindings * Term.term -> Term.term,
    mk_bound_var: string * Type.hol_type -> Term.term,
    lookup_binder_list: string -> Term.term list option,
    record_binder_block: string * int * Term.term -> unit,
    symbol_key: string -> string,
    type_symbol_key: string -> string,
    parse_choice: bool,
    parse_lambda: bool,
    parse_cpc_const: bool
  }

  (* Construction is selected before elaborating let bodies or binders.
     Proof dialects may use semantic terms as indices (notably CPC skolems),
     so retain those as backend values instead of forcing a HOL expansion.
     Lexical indices additionally preserve the legacy pre-LET variable role;
     ordinary recipes must not confuse them with external literal aliases. *)
  type 'a index_source =
    {tokens : unit -> string list,
     binding_type : string -> Type.hol_type option,
     heads : unit -> (string * 'a * int) list, sorts : Type.hol_type dict,
     callbacks : unit -> SmtLib_GraphBackend.index_callback list,
     symbol_key : string -> string, type_symbol_key : string -> string,
     parse_choice : bool, parse_lambda : bool, parse_cpc_const : bool,
     binder_lists : unit -> (string * Term.term list) list,
     fixed : Term.term option, literal : Term.term option ref,
     diagnostic : (unit -> Term.term option) option ref}
  datatype 'a construction_index =
      LiteralIndex of Term.term
    | ValueIndex of 'a * string
    | LexicalIndex of 'a * string
    | SourceIndex of 'a * 'a index_source
    | SymbolIndex of string
  type 'a construction_parse_fn =
    'a SmtLib_GraphBackend.frame -> string ->
    'a construction_index list -> 'a list -> 'a
  type 'a construction_dict =
    (string, 'a construction_parse_fn list) Redblackmap.dict
  (* Binder-list lookup distinguishes a missing alias (outer NONE) from
     retained non-variable operands (inner NONE). Recursive CPC grammar
     validates those operands only after the body and closing token. *)
  type ('a, 'limit) generic_construction_cfg = {
    backend : 'a SmtLib_GraphBackend.backend,
    frame : 'a SmtLib_GraphBackend.frame,
    symbol_key : string -> string,
    type_symbol_key : string -> string,
    index_limit : 'limit,
    parse_choice : bool,
    parse_lambda : bool,
    parse_cpc_const : bool,
    lookup_binder_list : string ->
      'a SmtLib_GraphBackend.binder option list option,
    binder_reference : 'a SmtLib_GraphBackend.frame -> string ->
      'a SmtLib_GraphBackend.binder,
    record_binder_block : string * int * 'a -> unit,
    ascribed_symbol : 'a SmtLib_GraphBackend.frame ->
      {name : string, constructor : string option, sort : Type.hol_type,
       arguments : 'a list} -> 'a,
    coerce_arguments : 'a SmtLib_GraphBackend.frame -> 'a list ->
      'a list * bool
  }
  (* The int entry points count index literals in int; the policy entry
     points use a resource-policy limit. *)
  type 'a construction_cfg = ('a, int) generic_construction_cfg
  type 'a policy_construction_cfg =
    ('a, SmtReplayResourcePolicy.limit) generic_construction_cfg
  datatype recipe_index =
      RecipeLiteral of Term.term
    | RecipeSymbol of string
    | RecipeOperand of {position : int, hol_type : Type.hol_type}

  datatype construction_role =
      ConstructionAtom
    | ConstructionApplication
    | ConstructionIndexed of string list
    | ConstructionAscribed of
        {constructor : string option, sort : Type.hol_type}
    | ConstructionLet of (string * string) list
    | ConstructionBinder of
        {kind : string, variables : (string * string * Type.hol_type) list}
    | ConstructionAnnotation
    (* CPC occurrence aliases retain a shared boundary, not a copied tree.
       The stamp is parse-local metadata, never semantic identity. *)
    | ConstructionReference of int
  datatype 'a construction_occurrence = ConstructionOccurrence of
    {value : 'a, role : construction_role, token : string,
     children : 'a construction_occurrence list}
  fun construction_value (ConstructionOccurrence {value, ...}) = value

  datatype query_command =
      QueryCheckSat of {
        assumptions: Term.term list,
        assertions: Term.term list,
        local_definitions: Term.term list,
        transfer_hypotheses: Term.term list
      }
    | QueryGetProof
    | QueryGetUnsatAssumptions
    | QueryGetUnsatCore
    | QueryGetModel
    | QueryGetValue of Term.term list
    | QueryGetAssignment
    | QueryGetAssertions
    | QueryGetInfo of string
    | QueryGetOption of string

  (* Check the bodies and parameter sorts of definitions. The quantifier
     and left-hand application used to encode a definition are synthetic.
     Consecutive check-sat commands may share their assertion and
     definition snapshots, but each can supply its own assumptions. *)
  fun query_fragment_terms queries =
    let
      fun definition_terms definition =
        let
          val (vars, body) = boolSyntax.strip_forall definition
          val definiens = Lib.snd (boolSyntax.dest_eq body)
            handle Feedback.HOL_ERR _ => body
        in definiens :: vars end
      fun add [] chunks = chunks
        | add terms chunks = terms :: chunks
      fun collect (QueryCheckSat {assumptions, assertions,
                     local_definitions, ...},
                   (old_assertions, old_defs, chunks)) =
            let
              val chunks = if Portable.pointer_eq (local_definitions, old_defs)
                then chunks
                else add (List.concat (List.map definition_terms
                  local_definitions)) chunks
              val chunks = if Portable.pointer_eq (assertions, old_assertions)
                then chunks else add assertions chunks
            in (assertions, local_definitions, add assumptions chunks) end
        | collect (_, saved) = saved
      val (_, _, reversed) = List.foldl collect ([], [], []) queries
    in case List.rev reversed of [terms] => terms
      | chunks => List.concat chunks end

  type surface_flags = SmtLib_Logics.surface_flags

  type command_state_snapshot = {
    logic: string,
    tydict: Type.hol_type dict,
    tmdict: Term.term dict,
    assertions: Term.term list,
    named_assertions: (string * Term.term) list,
    local_definitions: Term.term list,
    queries: query_command list,
    surface_flags: surface_flags
  }

  type checked_script = command_state_snapshot

local

  val ERR = Feedback.mk_HOL_ERR "SmtLib_Parser"
  val WARNING = Feedback.HOL_WARNING "SmtLib_Parser"

  val datatype_elaborator : datatype_elaborator option ref = ref NONE

  fun install_datatype_elaborator hooks =
    datatype_elaborator := SOME hooks

  (***************************************************************************)
  (* source-located SMT-LIB script AST                                       *)
  (***************************************************************************)

  fun loc_of (Located {loc, ...}) = loc
  fun node_of (Located {node, ...}) = node

  fun span_start (SourceSpan {start, ...}) = start
  fun span_stop (SourceSpan {stop, ...}) = stop

  fun source_pos_to_string ({line, column, ...}: source_pos) =
    "line " ^ Int.toString line ^ ", column " ^ Int.toString column

  fun source_span_to_string span =
    source_pos_to_string (span_start span)

  fun combine_span start_span stop_span =
    SourceSpan {start = span_start start_span, stop = span_stop stop_span}

  fun located loc node = Located {loc = loc, node = node}

  datatype token_kind = AtomToken | QuotedSymbolToken | StringToken

  datatype located_token = Token of {
    text: string,
    kind: token_kind,
    loc: source_span
  }

  fun token_text (Token {text, ...}) = text
  fun token_kind (Token {kind, ...}) = kind
  fun token_loc (Token {loc, ...}) = loc

  fun syntax_error fn_name loc msg =
    raise ERR fn_name (msg ^ " at " ^ source_span_to_string loc)

  fun mk_point_span pos = SourceSpan {start = pos, stop = pos}

  val unlocated_pos : source_pos = {line = 1, column = 1, offset = 0}
  val unlocated_span = mk_point_span unlocated_pos
  val open_paren = Token {text = "(", kind = AtomToken, loc = unlocated_span}
  val close_paren = Token {text = ")", kind = AtomToken, loc = unlocated_span}

  fun make_tokenizer_from_input track_locations cpc_lexical_policy
      z3_quoted_escapes token_byte_gate
      (input: unit -> char option) : unit -> located_token option =
  let
    datatype lookahead = NeedChar | NextChar of char | EndOfInput

    val lookahead = ref NeedChar
    val index = ref 0
    val line = ref 1
    val column = ref 1
    val (begin_token, add_token_char) =
      case token_byte_gate of
        NONE => (fn _ => (), fn c => fn chars => c :: chars)
      | SOME gate =>
          let
            val token_bytes = ref 0
            fun begin bytes = token_bytes := bytes
            fun add c chars =
              let val bytes = !token_bytes + 1
              in token_bytes := bytes; gate bytes; c :: chars end
          in
            (begin, add)
          end

    fun pos () = {line = !line, column = !column, offset = !index}

    (* A span costs two position records and the span itself, per token.
       Proof streams run to hundreds of megabytes and never report a span,
       so they are tokenized with 'track_locations' false; 'pos' itself
       stays exact, so the syntax errors below remain located either way. *)
    fun token_start () = pos ()
    fun token_span start =
      if track_locations then SourceSpan {start = start, stop = pos ()}
      else unlocated_span

    fun peek () =
      case !lookahead of
        NextChar c => SOME c
      | EndOfInput => NONE
      | NeedChar =>
          (case input () of
             SOME c => (lookahead := NextChar c; SOME c)
           | NONE => (lookahead := EndOfInput; NONE))

    (* Consume the byte already returned by peek without looking it up
       again. EOF stays cached and never advances the source position. *)
    fun consume c =
      (lookahead := NeedChar;
       index := !index + 1;
       if c = #"\n" then (line := !line + 1; column := 1)
       else column := !column + 1)

    fun advance () =
      case peek () of
        NONE => NONE
      | next as SOME c => (consume c; next)

    fun skip_comment () =
      case advance () of
        NONE => ()
      | SOME #"\n" => ()
      | SOME _ => skip_comment ()

    fun skip_space_and_comments () =
      case peek () of
        SOME #" " => (consume #" "; skip_space_and_comments ())
      | SOME #"\t" => (consume #"\t"; skip_space_and_comments ())
      | SOME #"\n" => (consume #"\n"; skip_space_and_comments ())
      | SOME #"\r" => (consume #"\r"; skip_space_and_comments ())
      | SOME #";" => (skip_comment (); skip_space_and_comments ())
      | _ => ()

    fun token kind start chars =
      let
        val text = String.implode (List.rev chars)
        val quoted = kind = QuotedSymbolToken
        val _ =
          if not cpc_lexical_policy then ()
          else
            ((if quoted then
                SmtLib_String_Literal.validate_lexical_text true text
              else if kind = StringToken then
                SmtLib_String_Literal.validate_cpc_string_lexical_text text
              else ());
             ())
            handle SmtLib_String_Literal.InvalidStringLiteral detail =>
              syntax_error "get_token" (mk_point_span start)
                ((if quoted then "quoted symbol" else "string literal") ^
                 " contains " ^ detail)
      in
        Token {text = text, kind = kind, loc = token_span start}
      end

    fun atom start chars =
      case peek () of
        NONE => token AtomToken start chars
      | SOME c =>
          if c = #" " orelse c = #"\t" orelse c = #"\n" orelse
             c = #"\r" orelse c = #"(" orelse c = #")" orelse c = #";"
          then token AtomToken start chars
          else (consume c; atom start (add_token_char c chars))

    fun quoted_symbol start chars =
      case advance () of
        NONE => syntax_error "get_token" (mk_point_span (pos ()))
          "unterminated quoted symbol"
      | SOME #"|" => token QuotedSymbolToken start chars
      | SOME #"\\" =>
          if not z3_quoted_escapes then
            quoted_symbol start (add_token_char #"\\" chars)
          else
            (case advance () of
               SOME #"\\" => quoted_symbol start (add_token_char #"\\" chars)
             | SOME #"|" => quoted_symbol start (add_token_char #"|" chars)
             | SOME escaped =>
                 syntax_error "get_token" (mk_point_span (pos ()))
                   ("unsupported Z3 quoted-symbol escape '\\" ^
                    String.str escaped ^ "'")
             | NONE => syntax_error "get_token" (mk_point_span (pos ()))
                 "truncated Z3 quoted-symbol escape")
      | SOME c => quoted_symbol start (add_token_char c chars)

    fun string_lit start chars =
      case advance () of
        NONE => syntax_error "get_token" (mk_point_span (pos ()))
          "unterminated string literal"
      | SOME #"\"" =>
          (case peek () of
             SOME #"\"" =>
               (consume #"\"";
                string_lit start (add_token_char #"\"" chars))
           | _ => token StringToken start chars)
      (* SMT-LIB 2.6 string literals have no backslash escapes; the only
         in-string escape is a doubled quote ("") handled above, so every
         other character (backslash included) is taken literally. *)
      | SOME c => string_lit start (add_token_char c chars)

    fun punctuation c (tok as Token {text, ...}) =
      if track_locations then
        let
          val start = token_start ()
          val _ = consume c
        in
          SOME (Token {text = text, kind = AtomToken, loc = token_span start})
        end
      else (consume c; SOME tok)
  in
    fn () =>
      (skip_space_and_comments ();
       case peek () of
         NONE => NONE
       | SOME #"(" => punctuation #"(" open_paren
       | SOME #")" => punctuation #")" close_paren
       | SOME #"|" =>
           let val start = token_start ()
               val _ = consume #"|"
               val _ = begin_token 0
           in SOME (quoted_symbol start []) end
       | SOME #"\"" =>
           let val start = token_start ()
               val _ = consume #"\""
               val _ = begin_token 0
           in SOME (string_lit start []) end
       | SOME c =>
           (* Plain atoms only need a start position for a located token. *)
           let val start = if track_locations then token_start ()
                           else unlocated_pos
               val _ = consume c
               val _ = begin_token 1
           in SOME (atom start [c]) end)
  end

  fun make_located_tokenizer (text: string) : unit -> located_token option =
  let
    val len = String.size text
    val index = ref 0

    fun input () =
      if !index >= len then NONE
      else
        let val c = String.sub (text, !index)
        in index := !index + 1; SOME c end
  in
    make_tokenizer_from_input true false false NONE input
  end

  (* Proof tokens reach the legacy proof dictionaries as plain strings.
     Mark token kinds with prefixes no SMT-LIB symbol can carry: control
     characters are excluded from simple symbols and quoted symbols.  CPC
     additionally needs quoted-symbol identity while validating unsupported
     raw terms; the Z3 proof tokenizer deliberately retains its old policy. *)
  val proof_string_token_prefix = "\001HolSmtString:"
  val proof_quoted_symbol_token_prefix = "\001HolSmtQuoted:"
  (* Adapter-only: raw marker prefixes are rejected below, and the quoted
     symbol grammar cannot produce a NUL in its decoded payload. *)
  val cpc_recursive_binders =
    proof_quoted_symbol_token_prefix ^ "\000cpc-recursive-binders"
  val cpc_recursive_named_binders =
    proof_quoted_symbol_token_prefix ^ "\000cpc-recursive-named-binders"

  fun proof_marker_collision text =
    String.isPrefix proof_string_token_prefix text orelse
    String.isPrefix proof_quoted_symbol_token_prefix text

  fun make_proof_tokenizer_with_eof preserve_quoted cpc_lexical_policy
      z3_quoted_escapes token_byte_gate eof input =
    let
      val next_token = make_tokenizer_from_input false cpc_lexical_policy
        z3_quoted_escapes token_byte_gate input
    in
      fn () =>
        case next_token () of
          SOME tok =>
            if token_kind tok = StringToken then
              proof_string_token_prefix ^ token_text tok
            else if proof_marker_collision (token_text tok) then
              raise ERR "make_proof_tokenizer_from_input"
                ("symbol '" ^ token_text tok ^
                 "' collides with a proof token marker")
            else if token_kind tok = QuotedSymbolToken andalso
                    preserve_quoted then
              proof_quoted_symbol_token_prefix ^ token_text tok
            else
              token_text tok
        | NONE => eof ()
    end

  fun make_proof_tokenizer_from_input preserve_quoted cpc_eof
      z3_quoted_escapes token_byte_gate =
    make_proof_tokenizer_with_eof preserve_quoted cpc_eof
      z3_quoted_escapes token_byte_gate
      (fn () => if cpc_eof then raise CPCProofEOF
        else raise ERR "make_proof_tokenizer_from_input" "end of stream")

  fun make_stream_input instream =
  let
    val chunk = ref ""
    val index = ref 0

    fun input () =
      if !index < String.size (!chunk) then
        let val c = String.sub (!chunk, !index)
        in index := !index + 1; SOME c end
      else
        let val next = TextIO.inputN (instream, 65536)
        in
          if String.size next = 0 then NONE
          else
            (chunk := next;
             index := 1;
             SOME (String.sub (next, 0)))
        end
  in input end

  fun make_proof_stream_tokenizer_with_policy preserve_quoted cpc_eof
      z3_quoted_escapes token_byte_gate instream =
    make_proof_tokenizer_from_input preserve_quoted cpc_eof
      z3_quoted_escapes token_byte_gate (make_stream_input instream)

  val make_proof_stream_tokenizer =
    make_proof_stream_tokenizer_with_policy false false false NONE
  val make_cpc_proof_stream_tokenizer =
    make_proof_stream_tokenizer_with_policy true true false NONE
  fun make_cpc_proof_tokenizer_from_input input =
    let fun checked_input () =
          input () handle CPCProofEOF =>
            raise ERR "make_cpc_proof_tokenizer_from_input"
              "supplier raised parser EOF"
    in make_proof_tokenizer_from_input true true false NONE
      checked_input end

  (* The generic graph grammar uses the same lexical policy as the
     generic stream tokenizer.  Only its EOF signal differs, so a caller
     can check completion without mistaking malformed input for EOF. *)
  fun make_proof_input_tokenizer input =
    let fun checked_input () =
          input () handle ProofEOF =>
            raise ERR "make_proof_input_tokenizer"
              "supplier raised parser EOF"
    in make_proof_tokenizer_with_eof false false false NONE
      (fn () => raise ProofEOF) checked_input end

  fun decoded_proof_token prefix token =
    if String.isPrefix prefix token then
      SOME (String.extract (token, String.size prefix, NONE))
    else
      NONE

  val proof_string_token = decoded_proof_token proof_string_token_prefix
  val proof_quoted_symbol_token =
    decoded_proof_token proof_quoted_symbol_token_prefix

  fun proof_symbol_text token =
    Option.getOpt (proof_quoted_symbol_token token, token)

  fun parse_script_tokens next_token : script_ast =
  let
    val last_loc =
      ref (mk_point_span {line = 1, column = 1, offset = 0})

    val pending_tokens = ref ([] : located_token list)
    val map_rank_apps = ref (NONE : source_span list ref option)

    fun get_next_token () =
      case !pending_tokens of
        tok :: rest => (pending_tokens := rest; SOME tok)
      | [] =>
          (case next_token () of
             NONE => NONE
           | SOME tok => (last_loc := token_loc tok; SOME tok))

    fun unread_token tok = pending_tokens := tok :: !pending_tokens

    fun eof_loc () =
      !last_loc

    fun need_token fn_name what =
      case get_next_token () of
        SOME tok => tok
      | NONE => syntax_error fn_name (eof_loc ()) ("expected " ^ what)

    fun expect_token fn_name expected tok =
      if token_text tok = expected then ()
      else syntax_error fn_name (token_loc tok)
        ("expected '" ^ expected ^ "', found '" ^ token_text tok ^ "'")

    fun parse_atom_name fn_name tok =
      if token_text tok = "(" orelse token_text tok = ")" then
        syntax_error fn_name (token_loc tok)
          ("expected atom, found '" ^ token_text tok ^ "'")
      else located (token_loc tok) (token_text tok)

    fun parse_until_rparen fn_name parse_item acc =
      let
        val tok = need_token fn_name "')'"
      in
        if token_text tok = ")" then
          (List.rev acc, tok)
        else
          parse_until_rparen fn_name parse_item (parse_item tok :: acc)
      end

    fun parse_sexp_from_first tok =
      if token_text tok = "(" then
        let
          val (items, close_tok) =
            parse_until_rparen "parse_sexp" parse_sexp_from_first []
          val loc = combine_span (token_loc tok) (token_loc close_tok)
        in
          located loc (SexpList items)
        end
      else if token_text tok = ")" then
        syntax_error "parse_sexp" (token_loc tok) "unexpected ')'"
      else
        located (token_loc tok) (SexpAtom (token_text tok))

    fun parse_sort_from_first tok =
      if token_text tok = "(" then
        let
          val head_tok = need_token "parse_sort" "sort head"
        in
          if token_text head_tok = "_" then
            let
              val name = parse_atom_name "parse_sort" (need_token "parse_sort" "indexed sort name")
              fun indices acc =
                let val tok = need_token "parse_sort" "')'"
                in
                  if token_text tok = ")" then (List.rev acc, tok)
                  else indices (parse_atom_name "parse_sort" tok :: acc)
                end
              val (idxs, close_tok) = indices []
              val loc = combine_span (token_loc tok) (token_loc close_tok)
            in
              located loc (SortIndexed (name, idxs))
            end
          else if token_text head_tok = ")" then
            syntax_error "parse_sort" (token_loc head_tok) "empty sort application"
          else
            let
              val head = parse_atom_name "parse_sort" head_tok
              val (args, close_tok) =
                parse_until_rparen "parse_sort" parse_sort_from_first []
              val loc = combine_span (token_loc tok) (token_loc close_tok)
            in
              located loc (SortApply (head, args))
            end
        end
      else if token_text tok = ")" then
        syntax_error "parse_sort" (token_loc tok) "unexpected ')'"
      else
        located (token_loc tok) (SortIdentifier (token_text tok))

    fun parse_sort () =
      parse_sort_from_first (need_token "parse_sort" "sort")

    fun parse_sorted_var_from_first tok =
      let
        val _ = expect_token "parse_sorted_var" "(" tok
        val name = parse_atom_name "parse_sorted_var"
          (need_token "parse_sorted_var" "variable name")
        val sort = parse_sort ()
        val close_tok = need_token "parse_sorted_var" "')'"
        val _ = expect_token "parse_sorted_var" ")" close_tok
        val loc = combine_span (token_loc tok) (token_loc close_tok)
      in
        located loc (SortedVar (name, sort))
      end

    fun parse_sorted_var_list () =
      let
        val open_tok = need_token "parse_sorted_var_list" "'('"
        val _ = expect_token "parse_sorted_var_list" "(" open_tok
        val (vars, _) =
          parse_until_rparen "parse_sorted_var_list"
            parse_sorted_var_from_first []
      in
        vars
      end

    fun parse_qualified_identifier_from_first tok =
      if token_text tok = "(" then
        let
          val underscore = need_token "parse_term" "'_'"
          val _ = expect_token "parse_term" "_" underscore
          val name_tok = need_token "parse_term" "indexed identifier name"
          val _ =
            if token_kind name_tok = StringToken then
              syntax_error "parse_term" (token_loc name_tok)
                "expected indexed identifier name"
            else
              ()
          fun parse_index index_tok =
            if token_text index_tok = "(" orelse
               token_kind index_tok = StringToken then
              syntax_error "parse_term" (token_loc index_tok)
                "expected identifier index"
            else
              located (token_loc index_tok)
                (TermIdentifier (token_text index_tok))
          val (indices, close_tok) =
            parse_until_rparen "parse_term" parse_index []
          val _ =
            if List.null indices then
              syntax_error "parse_term" (token_loc close_tok)
                "indexed identifier requires at least one index"
            else
              ()
          val loc = combine_span (token_loc tok) (token_loc close_tok)
        in
          located loc
            (TermIndexed
              (parse_atom_name "parse_term" name_tok, indices))
        end
      else if token_text tok = ")" orelse token_kind tok = StringToken then
        syntax_error "parse_term" (token_loc tok)
          "expected qualified identifier"
      else
        located (token_loc tok) (TermIdentifier (token_text tok))

    fun parse_term_from_first tok =
      if token_text tok = "(" then
        parse_term_list tok
      else if token_text tok = ")" then
        syntax_error "parse_term" (token_loc tok) "unexpected ')'"
      else if token_kind tok = StringToken then
        located (token_loc tok) (TermString (token_text tok))
      else
        located (token_loc tok) (TermIdentifier (token_text tok))

    and parse_term_list open_tok =
      let
        val head_tok = need_token "parse_term" "term head"
        val head_text = token_text head_tok
        val reserved_head = token_kind head_tok = AtomToken
      in
        if reserved_head andalso head_text = "_" then
          let
            val first_tok = need_token "parse_term"
              "indexed term name or apply head"
            val first_text = token_text first_tok
            val atom_constant =
              token_kind first_tok = AtomToken andalso
              (SmtLib_Theories.is_numeral first_text orelse
               Lib.can SmtLib_Theories.real_of_decimal first_text orelse
               String.isPrefix "#b" first_text orelse
               String.isPrefix "#x" first_text)
            (* A quoted symbol is an ordinary term even when its text is the
               name of an indexed family (for example, |_|). *)
            val symbol_first =
              token_kind first_tok = AtomToken andalso
              first_text <> "(" andalso first_text <> ")" andalso
              not atom_constant
          in
            if symbol_first then
              let
                val parse_index =
                  if first_text = "map" then parse_map_index
                  else parse_term_from_first
                val (indices, close_tok) =
                  parse_until_rparen "parse_term" parse_index []
                val loc = combine_span
                  (token_loc open_tok) (token_loc close_tok)
              in
                located loc
                  (TermIndexed
                    (parse_atom_name "parse_term" first_tok, indices))
              end
            else
              let
                val rator = parse_term_from_first first_tok
                val (args, close_tok) =
                  parse_until_rparen "parse_term" parse_term_from_first []
                val loc = combine_span
                  (token_loc open_tok) (token_loc close_tok)
              in
                located loc
                  (TermApplyOperator
                    (located (token_loc head_tok) head_text, rator, args))
              end
          end
        else if reserved_head andalso head_text = "@" then
          let
            val rator = parse_term_from_first
              (need_token "parse_term" "apply head")
            val (args, close_tok) =
              parse_until_rparen "parse_term" parse_term_from_first []
            val loc = combine_span (token_loc open_tok) (token_loc close_tok)
          in
            located loc
              (TermApplyOperator
                (located (token_loc head_tok) head_text, rator, args))
          end
        else if reserved_head andalso head_text = "as" then
          let
            val term = parse_qualified_identifier_from_first
              (need_token "parse_term" "ascribed identifier")
            val sort = parse_sort ()
            val close_tok = need_token "parse_term" "')'"
            val _ = expect_token "parse_term" ")" close_tok
            val loc = combine_span (token_loc open_tok) (token_loc close_tok)
          in
            located loc (TermAscribed (term, sort))
          end
        else if reserved_head andalso head_text = "set.comprehension" then
          let
            val first_tok = need_token "parse_term"
              "set comprehension variables or argument"
          in
            if token_text first_tok = "(" then
              let
                val var_first = need_token "parse_term"
                  "set comprehension variable or argument"
              in
                if token_text var_first <> "(" then
                  let
                    val _ = unread_token var_first
                    val first = parse_term_from_first first_tok
                    val (args, close_tok) =
                      parse_until_rparen "parse_term" parse_term_from_first
                        [first]
                    val loc = combine_span (token_loc open_tok)
                      (token_loc close_tok)
                    val head = located (token_loc head_tok)
                      (TermIdentifier "set.comprehension")
                  in
                    located loc (TermApply (head, args))
                  end
                else
                  let
                    val var_name = need_token "parse_term"
                      "set comprehension variable or argument"
                    val _ = unread_token var_name
                    val first_is_qualified =
                      token_text var_name = "_" orelse
                      token_text var_name = "as"
                  in
                    if first_is_qualified then
                      let
                        val _ = unread_token var_first
                        val first = parse_term_from_first first_tok
                        val (args, close_tok) =
                          parse_until_rparen "parse_term" parse_term_from_first
                            [first]
                        val loc = combine_span (token_loc open_tok)
                          (token_loc close_tok)
                        val head = located (token_loc head_tok)
                          (TermIdentifier "set.comprehension")
                      in
                        located loc (TermApply (head, args))
                      end
                    else
                      let
                    val first_var = parse_sorted_var_from_first var_first
                    val (rest_vars, _) =
                      parse_until_rparen "parse_term"
                        parse_sorted_var_from_first []
                    val vars = first_var :: rest_vars
                    val _ =
                      if List.null vars then
                        syntax_error "parse_term" (token_loc head_tok)
                          "set.comprehension requires a nonempty sorted-variable list"
                      else ()
                val predicate = parse_term_from_first
                  (need_token "parse_term" "set comprehension predicate")
                val value = parse_term_from_first
                  (need_token "parse_term" "set comprehension value")
                val close_tok = need_token "parse_term" "')'"
                val _ = expect_token "parse_term" ")" close_tok
                val loc = combine_span (token_loc open_tok) (token_loc close_tok)
                val head = located (token_loc head_tok)
                  (TermIdentifier "set.comprehension")
                val predicate = located (loc_of predicate)
                  (TermLambda (vars, predicate))
                val value = located (loc_of value) (TermLambda (vars, value))
                  in
                    located loc (TermApply (head, [predicate, value]))
                      end
                  end
              end
            else
              let
                val first = parse_term_from_first first_tok
                val (args, close_tok) =
                  parse_until_rparen "parse_term" parse_term_from_first [first]
                val loc = combine_span (token_loc open_tok) (token_loc close_tok)
                val head = located (token_loc head_tok)
                  (TermIdentifier "set.comprehension")
              in
                located loc (TermApply (head, args))
              end
          end
        else if reserved_head andalso head_text = "let" then
          let
            val bindings_open = need_token "parse_term" "'('"
            val _ = expect_token "parse_term" "(" bindings_open
            fun parse_binding tok =
              let
                val _ = expect_token "parse_term" "(" tok
                val name = parse_atom_name "parse_term"
                  (need_token "parse_term" "let binding name")
                val term = parse_term_from_first (need_token "parse_term" "let binding term")
                val close_tok = need_token "parse_term" "')'"
                val _ = expect_token "parse_term" ")" close_tok
              in
                (name, term)
              end
            val (bindings, _) =
              parse_until_rparen "parse_term" parse_binding []
            val body = parse_term_from_first (need_token "parse_term" "let body")
            val close_tok = need_token "parse_term" "')'"
            val _ = expect_token "parse_term" ")" close_tok
            val loc = combine_span (token_loc open_tok) (token_loc close_tok)
          in
            located loc (TermLet (bindings, body))
          end
        else if reserved_head andalso head_text = "match" then
          let
            fun parse_pattern_from_first tok =
              if token_text tok = "(" then
                let
                  val ctor = parse_atom_name "parse_match_pattern"
                    (need_token "parse_match_pattern" "constructor name")
                  fun parse_binder tok =
                    if token_text tok = "(" orelse token_text tok = ")" then
                      syntax_error "parse_match_pattern" (token_loc tok)
                        ("expected flat pattern binder, found '" ^
                         token_text tok ^ "'")
                    else
                      parse_atom_name "parse_match_pattern" tok
                  val (binders, close_tok) =
                    parse_until_rparen "parse_match_pattern" parse_binder []
                  val loc = combine_span (token_loc tok) (token_loc close_tok)
                in
                  located loc (MatchPatternConstructor (ctor, binders))
                end
              else if token_text tok = ")" then
                syntax_error "parse_match_pattern" (token_loc tok)
                  "unexpected ')'"
              else
                located (token_loc tok)
                  (MatchPatternAtom
                    (located (token_loc tok) (token_text tok)))

            fun parse_branch tok =
              let
                val _ = expect_token "parse_match_branch" "(" tok
                val pattern = parse_pattern_from_first
                  (need_token "parse_match_branch" "match pattern")
                val body = parse_term_from_first
                  (need_token "parse_match_branch" "match branch body")
                val close_tok = need_token "parse_match_branch" "')'"
                val _ = expect_token "parse_match_branch" ")" close_tok
                val loc = combine_span (token_loc tok) (token_loc close_tok)
              in
                located loc (MatchCase (pattern, body))
              end

            val scrutinee = parse_term_from_first
              (need_token "parse_term" "match scrutinee")
            val branches_open = need_token "parse_term" "match branch list"
            val _ = expect_token "parse_term" "(" branches_open
            val (branches, _) =
              parse_until_rparen "parse_term" parse_branch []
            val close_tok = need_token "parse_term" "')'"
            val _ = expect_token "parse_term" ")" close_tok
            val loc = combine_span (token_loc open_tok) (token_loc close_tok)
          in
            located loc (TermMatch (scrutinee, branches))
          end
        else if reserved_head andalso
                (head_text = "forall" orelse head_text = "exists" orelse
                 head_text = "lambda") then
          let
            val vars = parse_sorted_var_list ()
            val _ =
              if head_text = "lambda" andalso List.null vars then
                syntax_error "parse_term" (token_loc head_tok)
                  "lambda requires at least one sorted variable"
              else ()
            val body = parse_term_from_first
              (need_token "parse_term" "binder body")
            val close_tok = need_token "parse_term" "')'"
            val _ = expect_token "parse_term" ")" close_tok
            val loc = combine_span (token_loc open_tok) (token_loc close_tok)
          in
            if head_text = "forall" then
              located loc (TermForall (vars, body))
            else if head_text = "exists" then
              located loc (TermExists (vars, body))
            else
              located loc (TermLambda (vars, body))
          end
        else if reserved_head andalso head_text = "!" then
          let
            val term = parse_term_from_first (need_token "parse_term" "annotated term")
            val (attrs, close_tok) =
              parse_until_rparen "parse_term" parse_sexp_from_first []
            val loc = combine_span (token_loc open_tok) (token_loc close_tok)
          in
            located loc (TermAnnotated (term, attrs))
          end
        else
          let
            val head = parse_term_from_first head_tok
            val (args, close_tok) =
              parse_until_rparen "parse_term" parse_term_from_first []
            val loc = combine_span (token_loc open_tok) (token_loc close_tok)
            val _ =
              if not (List.null args) then ()
              else
                case !map_rank_apps of
                  SOME apps => apps := loc :: !apps
                | NONE => syntax_error "parse_term" loc
                    "function application requires at least one argument"
          in
            located loc (TermApply (head, args))
          end
      end

    (* A singleton rank domain uses [(S)], which is only a list here.
       Recognize it structurally and keep ordinary term parsing unchanged. *)
    and parse_map_index tok =
      let
        val apps = ref []
        val index = Portable.with_flag (map_rank_apps, SOME apps)
          parse_term_from_first tok
        fun reject span =
          syntax_error "parse_term" span
            "function application requires at least one argument"
      in
        case !apps of
          [] => index
        | [span] =>
            (case node_of index of
               TermApply (f, [domain, _]) =>
                 if span = loc_of domain andalso
                    (case node_of f of
                       TermIdentifier _ => true
                     | TermIndexed _ => true
                     | _ => false)
                 then index else reject span
             | _ => reject span)
        | spans => reject (List.last spans)
      end

    fun parse_sort_list () =
      let
        val open_tok = need_token "parse_sort_list" "'('"
        val _ = expect_token "parse_sort_list" "(" open_tok
        val (sorts, _) =
          parse_until_rparen "parse_sort_list" parse_sort_from_first []
      in
        sorts
      end

    fun parse_symbol_list () =
      let
        val open_tok = need_token "parse_symbol_list" "'('"
        val _ = expect_token "parse_symbol_list" "(" open_tok
        val (symbols, _) =
          parse_until_rparen "parse_symbol_list"
            (parse_atom_name "parse_symbol_list") []
      in
        symbols
      end

    fun parse_datatype_selector_from_first tok =
      let
        val _ = expect_token "parse_datatype_selector" "(" tok
        val name = parse_atom_name "parse_datatype_selector"
          (need_token "parse_datatype_selector" "selector name")
        val sort = parse_sort ()
        val close_tok = need_token "parse_datatype_selector" "')'"
        val _ = expect_token "parse_datatype_selector" ")" close_tok
        val loc = combine_span (token_loc tok) (token_loc close_tok)
      in
        located loc (DatatypeSelector (name, sort))
      end

    fun parse_datatype_constructor_from_first tok =
      let
        val _ = expect_token "parse_datatype_constructor" "(" tok
        val name = parse_atom_name "parse_datatype_constructor"
          (need_token "parse_datatype_constructor" "constructor name")
        fun parse_selector tok =
          if token_text tok = "(" then
            parse_datatype_selector_from_first tok
          else
            syntax_error "parse_datatype_constructor" (token_loc tok)
              ("expected selector declaration or ')', found '" ^
               token_text tok ^ "'")
        val (selectors, close_tok) =
          parse_until_rparen "parse_datatype_constructor" parse_selector []
        val loc = combine_span (token_loc tok) (token_loc close_tok)
        val tester = located (loc_of name) (DatatypeTester name)
      in
        located loc (DatatypeConstructor (name, tester, selectors))
      end

    fun parse_datatype_constructor_list_from_open open_tok =
      let
        val _ = expect_token "parse_datatype_constructor_list" "(" open_tok
        fun parse_constructor tok =
          if token_text tok = "(" then
            parse_datatype_constructor_from_first tok
          else
            syntax_error "parse_datatype_constructor_list" (token_loc tok)
              ("expected constructor declaration or ')', found '" ^
               token_text tok ^ "'")
        val (constructors, close_tok) =
          parse_until_rparen "parse_datatype_constructor_list"
            parse_constructor []
      in
        (constructors, close_tok)
      end

    fun parse_datatype_decl_from_first tok =
      let
        val _ = expect_token "parse_datatype_decl" "(" tok
        val next = need_token "parse_datatype_decl"
          "'par' or constructor declaration"
      in
        if token_text next = "par" then
          let
            val params = parse_symbol_list ()
            val ctors_open = need_token "parse_datatype_decl"
              "constructor declaration list"
            val (constructors, close_ctors) =
              parse_datatype_constructor_list_from_open ctors_open
            val close_tok = need_token "parse_datatype_decl" "')'"
            val _ = expect_token "parse_datatype_decl" ")" close_tok
            val loc = combine_span (token_loc tok) (token_loc close_tok)
          in
            located loc (DatatypeDecl (params, constructors))
          end
        else if token_text next = "(" then
          let
            val first_ctor = parse_datatype_constructor_from_first next
            fun parse_constructor tok =
              if token_text tok = "(" then
                parse_datatype_constructor_from_first tok
              else
                syntax_error "parse_datatype_decl" (token_loc tok)
                  ("expected constructor declaration or ')', found '" ^
                   token_text tok ^ "'")
            val (rest, close_tok) =
              parse_until_rparen "parse_datatype_decl" parse_constructor []
            val loc = combine_span (token_loc tok) (token_loc close_tok)
          in
            located loc (DatatypeDecl ([], first_ctor :: rest))
          end
        else
          syntax_error "parse_datatype_decl" (token_loc next)
            ("expected 'par' or constructor declaration, found '" ^
             token_text next ^ "'")
      end

    fun parse_datatype_binding_from_first tok =
      let
        val _ = expect_token "parse_datatype_binding" "(" tok
        val name = parse_atom_name "parse_datatype_binding"
          (need_token "parse_datatype_binding" "datatype name")
        val arity = parse_atom_name "parse_datatype_binding"
          (need_token "parse_datatype_binding" "datatype arity")
        val close_tok = need_token "parse_datatype_binding" "')'"
        val _ = expect_token "parse_datatype_binding" ")" close_tok
        val loc = combine_span (token_loc tok) (token_loc close_tok)
      in
        located loc (DatatypeBinding (name, arity))
      end

    fun parse_datatype_binding_list () =
      let
        val open_tok = need_token "parse_datatype_binding_list" "'('"
        val _ = expect_token "parse_datatype_binding_list" "(" open_tok
        val (bindings, _) =
          parse_until_rparen "parse_datatype_binding_list"
            parse_datatype_binding_from_first []
      in
        bindings
      end

    fun parse_datatype_decl_list () =
      let
        val open_tok = need_token "parse_datatype_decl_list" "'('"
        val _ = expect_token "parse_datatype_decl_list" "(" open_tok
        val (decls, _) =
          parse_until_rparen "parse_datatype_decl_list"
            parse_datatype_decl_from_first []
      in
        decls
      end

    fun parse_function_signature_from_first tok =
      let
        val _ = expect_token "parse_function_signature" "(" tok
        val name = parse_atom_name "parse_function_signature"
          (need_token "parse_function_signature" "function name")
        val vars = parse_sorted_var_list ()
        val range = parse_sort ()
        val close_tok = need_token "parse_function_signature" "')'"
        val _ = expect_token "parse_function_signature" ")" close_tok
        val loc = combine_span (token_loc tok) (token_loc close_tok)
      in
        located loc (FunctionSignature (name, vars, range))
      end

    fun parse_function_signature_list () =
      let
        val open_tok = need_token "parse_function_signature_list" "'('"
        val _ = expect_token "parse_function_signature_list" "(" open_tok
        val (sigs, _) =
          parse_until_rparen "parse_function_signature_list"
            parse_function_signature_from_first []
      in
        sigs
      end

    fun parse_term_list_ast () =
      let
        val open_tok = need_token "parse_term_list" "'('"
        val _ = expect_token "parse_term_list" "(" open_tok
        val (terms, _) =
          parse_until_rparen "parse_term_list" parse_term_from_first []
      in
        terms
      end

    fun parse_empty_command fn_name open_tok node =
      let
        val close_tok = need_token fn_name "')'"
        val _ = expect_token fn_name ")" close_tok
      in
        located (combine_span (token_loc open_tok) (token_loc close_tok)) node
      end

    fun parse_command_from_first open_tok =
      let
        val _ = expect_token "parse_command" "(" open_tok
        val cmd_tok = need_token "parse_command" "command name"
        val cmd = token_text cmd_tok
        fun command_error loc msg =
          syntax_error "parse_command" loc (cmd ^ ": " ^ msg)
        fun command_need what =
          case get_next_token () of
            SOME tok => tok
          | NONE => command_error (eof_loc ()) ("expected " ^ what)
        fun command_expect expected tok =
          if token_text tok = expected then ()
          else command_error (token_loc tok)
            ("expected '" ^ expected ^ "', found '" ^ token_text tok ^ "'")
        fun command_atom what =
          let val tok = command_need what
          in
            if token_text tok = "(" orelse token_text tok = ")" then
              command_error (token_loc tok)
                ("expected atom, found '" ^ token_text tok ^ "'")
            else
              located (token_loc tok) (token_text tok)
          end
        fun finish node close_tok =
          located (combine_span (token_loc open_tok) (token_loc close_tok)) node
        fun finish_with_close node =
          let
            val close_tok = command_need "')'"
            val _ = command_expect ")" close_tok
          in
            finish node close_tok
          end
        fun parse_optional_atom_command what mk =
          let
            val tok = command_need ("')' or " ^ what)
          in
            if token_text tok = ")" then
              finish (mk NONE) tok
            else if token_text tok = "(" then
              command_error (token_loc tok)
                ("expected atom, found '" ^ token_text tok ^ "'")
            else
              let
                val arg = located (token_loc tok) (token_text tok)
                val close_tok = command_need "')'"
                val _ = command_expect ")" close_tok
              in
                finish (mk (SOME arg)) close_tok
              end
          end
        fun parse_command_term_list what =
          let
            val open_args = command_need what
            val _ = command_expect "(" open_args
            val (terms, close_args) =
              parse_until_rparen "parse_command" parse_term_from_first []
            val close_tok = command_need "')'"
            val _ = command_expect ")" close_tok
          in
            (terms, close_tok)
          end
      in
        case cmd of
          "set-info" =>
            let val (items, close_tok) =
                  parse_until_rparen "parse_command" parse_sexp_from_first []
            in finish (CmdSetInfo items) close_tok end
        | "set-option" =>
            let val (items, close_tok) =
                  parse_until_rparen "parse_command" parse_sexp_from_first []
            in finish (CmdSetOption items) close_tok end
        | "set-logic" =>
            let
              val logic = command_atom "logic name"
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdSetLogic logic) close_tok
            end
        | "get-info" =>
            let
              val keyword = command_atom "info keyword"
            in
              finish_with_close (CmdGetInfo keyword)
            end
        | "get-option" =>
            let
              val keyword = command_atom "option keyword"
            in
              finish_with_close (CmdGetOption keyword)
            end
        | "declare-sort" =>
            let
              val name = command_atom "sort name"
              val arity = command_atom "sort arity"
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdDeclareSort (name, arity)) close_tok
            end
        | "define-sort" =>
            let
              val name = command_atom "sort name"
              val params = parse_symbol_list ()
              val body = parse_sort ()
            in
              finish_with_close (CmdDefineSort (name, params, body))
            end
        | "declare-const" =>
            let
              val name = command_atom "constant name"
              val sort = parse_sort ()
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdDeclareConst (name, sort)) close_tok
            end
        | "declare-fun" =>
            let
              val name = command_atom "function name"
              val domain = parse_sort_list ()
              val range = parse_sort ()
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdDeclareFun (name, domain, range)) close_tok
            end
        | "define-const" =>
            let
              val name = command_atom "constant name"
              val sort = parse_sort ()
              val body = parse_term_from_first
                (command_need "constant definition body")
            in
              finish_with_close (CmdDefineConst (name, sort, body))
            end
        | "define-fun" =>
            let
              val name = command_atom "function name"
              val vars = parse_sorted_var_list ()
              val range = parse_sort ()
              val body = parse_term_from_first (command_need "function body")
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdDefineFun (name, vars, range, body)) close_tok
            end
        | "define-fun-rec" =>
            let
              val name = command_atom "recursive function name"
              val vars = parse_sorted_var_list ()
              val range = parse_sort ()
              val body = parse_term_from_first
                (command_need "recursive function body")
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdDefineFunRec (name, vars, range, body)) close_tok
            end
        | "define-funs-rec" =>
            let
              val sigs = parse_function_signature_list ()
              val bodies = parse_term_list_ast ()
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdDefineFunsRec (sigs, bodies)) close_tok
            end
        | "declare-datatype" =>
            let
              val name = command_atom "datatype name"
              val decl = parse_datatype_decl_from_first
                (command_need "datatype declaration")
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdDeclareDatatype (name, decl)) close_tok
            end
        | "declare-datatypes" =>
            let
              val bindings = parse_datatype_binding_list ()
              val decls = parse_datatype_decl_list ()
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdDeclareDatatypes (bindings, decls)) close_tok
            end
        | "assert" =>
            let
              val term = parse_term_from_first (command_need "assertion")
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdAssert term) close_tok
            end
        | "push" => parse_optional_atom_command "push level" CmdPush
        | "pop" => parse_optional_atom_command "pop level" CmdPop
        | "reset" => parse_empty_command "parse_command" open_tok CmdReset
        | "reset-assertions" =>
            parse_empty_command "parse_command" open_tok CmdResetAssertions
        | "check-sat" => parse_empty_command "parse_command" open_tok CmdCheckSat
        | "check-sat-assuming" =>
            let
              val (assumptions, close_tok) =
                parse_command_term_list "assumption list"
            in
              finish (CmdCheckSatAssuming assumptions) close_tok
            end
        | "get-proof" => parse_empty_command "parse_command" open_tok CmdGetProof
        | "get-unsat-assumptions" =>
            parse_empty_command "parse_command" open_tok CmdGetUnsatAssumptions
        | "get-unsat-core" =>
            parse_empty_command "parse_command" open_tok CmdGetUnsatCore
        | "get-model" => parse_empty_command "parse_command" open_tok CmdGetModel
        | "get-value" =>
            let
              val (terms, close_tok) =
                parse_command_term_list "value term list"
            in
              finish (CmdGetValue terms) close_tok
            end
        | "get-assignment" =>
            parse_empty_command "parse_command" open_tok CmdGetAssignment
        | "get-assertions" =>
            parse_empty_command "parse_command" open_tok CmdGetAssertions
        | "echo" =>
            let
              val msg = command_atom "echo string"
              val close_tok = command_need "')'"
              val _ = command_expect ")" close_tok
            in
              finish (CmdEcho msg) close_tok
            end
        | "exit" => parse_empty_command "parse_command" open_tok CmdExit
        | _ =>
            let val (payload, close_tok) =
                  parse_until_rparen "parse_command" parse_sexp_from_first []
            in
              finish (CmdUnknown (located (token_loc cmd_tok) cmd, payload))
                close_tok
            end
      end

    fun parse_commands acc =
      case get_next_token () of
        NONE => List.rev acc
      | SOME tok =>
          if token_text tok = "(" then
            parse_commands (parse_command_from_first tok :: acc)
          else
            syntax_error "parse_script" (token_loc tok)
              ("expected command, found '" ^ token_text tok ^ "'")
  in
    parse_commands []
  end

  fun parse_script_string text =
    parse_script_tokens (make_located_tokenizer text)

  fun parse_script_file path =
    Portable.bracket (fn () => TextIO.openIn path) TextIO.closeIn
      (fn instream => parse_script_tokens
        (make_tokenizer_from_input true false false NONE
          (make_stream_input instream)))

  (***************************************************************************)
  (* parsing of types/terms                                                  *)
  (***************************************************************************)

  (* 'parse_type' parses an SMT-LIB 2 type, returning a HOL4 type.

     'parse_term' parses an SMT-LIB 2 term, returning a HOL4 term.

     There are various requirements that affect the implementation:
     1. Parsing must be reasonably fast (i.e., dictionary-based, at
     least for most tokens). 2. The dictionary depends on the SMT-LIB
     logic, and possibly on local term definitions ("let"). 3. Due to
     overloading, there may be several dictionary entries for the same
     token. 4. Parsing a function symbol in some cases requires that
     the function arguments have been parsed (e.g., to instantiate
     types and to resolve overloading). 5. Parsing must deal with
     indexed identifiers, i.e., "(_ token m n ...)". 6. Parsing must
     deal with numerals. At least for these (but also for indexed
     tokens of the form tokenX, with X a numeral), a dictionary-based
     approach is not sufficient in general (but should still be used
     if possible).

     These are my solutions: 1. 'parse_term' takes a dictionary
     argument. 2. The dictionary is properly initialized by the
     caller. 3. The dictionary maps tokens to a list of parsing
     functions. 4. Each parsing function maps a (possibly empty) list
     of function arguments (parsed as HOL terms) to the HOL term that
     results from applying the (function corresponding to the) token
     to these arguments. It raises 'HOL_ERR' if the arguments are not
     valid. 'parse_term' uses the result of the first parsing function
     that does not raise 'HOL_ERR'. 5. Each parsing function
     additionally takes a list of indices, each one a `Term.term`. This
     list will be empty for non-indexed identifiers, and non-empty for
     indexed identifiers. Non-indexed identifiers are therefore
     parsed as a special case of indexed identifiers. This allows
     parsing functions for indexed and non-indexed identifiers to be
     stored in the same dictionary. 6. To deal with numerals and other
     tokens for which a dictionary-based approach is not sufficient,
     the dictionary additionally contains an entry for "_". If there
     is no dictionary entry for a token (or every parsing function in
     its dictionary entry raised 'HOL_ERR'), 'parse_term' uses the
     result of the first parsing function in the entry for "_" that
     does not raise 'HOL_ERR'. If that catch-all also rejects a token
     with no named dictionary entry, the token is reported as an unknown
     symbol; a literal-specific catch-all error is not its diagnosis.
     So the dictionary key "_" is NOT used
     for indexed identifiers (which are instead keyed by the first
     token following "_" in SMT-LIB syntax), but is instead used as a
     catch-all entry. The token itself is passed verbatim.

     FIXME: The current setup doesn't do implicit conversions
            properly. Certain SMT-LIB logics, e.g., AUFLIRA, insert
            implicit conversions, e.g., from Int to Real, under
            certain conditions. These could perhaps be inserted by
            'parse_compound_term' (below), only there is no way at the
            moment to tell 'parse_compound_term' what the conversions
            are, and when they should be applied.

     Some of the basic infrastructure for parsing types/terms is
     identical, but some of the high-level parsing functions
     necessarily differ: parsing terms requires two dictionaries (one
     for declared types, one for declared terms), while parsing types
     only requires one dictionary (for declared types). *)

  val unknown_symbol_diagnostic =
    "unknown symbol (no dictionary entry)"

  val unknown_symbol_origin = "t_with_args_unknown_symbol"

  fun select_dictionary_entry invoke render_index dict
      (marked_token : string) (key : string) indices args =
  let
    (* A CPC quoted symbol is keyed by its marked spelling.  Its parse
       function receives only the decoded display spelling, but lookup never
       falls through to an unquoted builtin or the literal catch-all. *)
    val quoted = proof_quoted_symbol_token marked_token
    val token = Option.getOpt (quoted, marked_token)
    fun try_fns [] last_err = (NONE, last_err)
      | try_fns (f :: fs) last_err =
          (SOME (invoke f token indices args), last_err)
          handle Interrupt => raise Interrupt
               | SmtLib_Theories.ParseDecline
                   (Feedback.HOL_ERR holerr) => try_fns fs (SOME holerr)
               | SmtLib_Theories.ParseDecline exn => raise exn
               | error as Timeout.TIMEOUT _ => raise error
               | error as Feedback.HOL_ERR _ => raise error
    val primary_fns = Option.getOpt (Redblackmap.peek (dict, key), [])
    fun catch_all_fns () =
      if Option.isSome quoted then []
      else Option.getOpt (Redblackmap.peek (dict, "_"), [])
    (* Diagnostics use the decoded symbol spelling used by callbacks.  The
       separate [quoted] bit above still controls lexical fall-through. *)
    val diagnostic_token = token
    fun generic_msg detail =
      "failed to parse '" ^ diagnostic_token ^ "' (with indices [" ^
      String.concatWith ", " (List.map render_index indices) ^
      "] and " ^ Int.toString (List.length args) ^ " argument(s))" ^
      detail
  in
    case try_fns primary_fns NONE of
      (SOME result, _) => result
    | (NONE, primary_err) =>
        (case try_fns (catch_all_fns ()) NONE of
           (SOME result, _) => result
         | (NONE, catch_all_err) =>
             (* The entry registered under this very name knows why it
                rejected the input; the '_' catch-all only knows that the
                token is not one of its own literals.  Report the specific
                reason, so an enumerated diagnostic is not masked by a
                generic one. *)
             if List.null primary_fns then
               raise SmtLib_Theories.ParseDecline
                 (Feedback.mk_HOL_ERR "SmtLib_Parser"
                   unknown_symbol_origin
                   (generic_msg (": " ^ unknown_symbol_diagnostic)))
             else
               (case (primary_err, catch_all_err) of
                  (SOME holerr, _) =>
                    raise SmtLib_Theories.ParseDecline
                      (Feedback.mk_HOL_ERR "SmtLib_Parser" "t_with_args"
                        (generic_msg (": " ^ Feedback.message_of holerr)))
                | (NONE, SOME holerr) =>
                    raise SmtLib_Theories.ParseDecline
                      (Feedback.mk_HOL_ERR "SmtLib_Parser" "t_with_args"
                        (generic_msg (": " ^ Feedback.message_of holerr)))
                | (NONE, NONE) =>
                    raise SmtLib_Theories.ParseDecline
                      (Feedback.mk_HOL_ERR "SmtLib_Parser" "t_with_args"
                        (generic_msg ""))))
  end

  fun t_with_args_raw_key dict marked_token key indices args =
    select_dictionary_entry (fn parse => parse) Hol_pp.term_to_string
      dict marked_token key indices args

  fun t_with_args_raw dict token indices args =
    t_with_args_raw_key dict token token indices args

  fun t_with_args dict token indices args =
    t_with_args_raw dict token indices args
    handle SmtLib_Theories.ParseDecline exn => raise exn

  (* Elaborate the index before looking at the next operand, so its errors
     precede later malformed syntax. Only the sort head needs lookahead;
     callers replay that prefix without retrying sort errors as terms. *)
  fun cpc_const_sort_operand symbol_key tydict parse_index get_token =
    let
      val first = get_token ()
    in if first = ")" then (NONE,false,[first]) else
      let val index = parse_index first
          val second = get_token ()
          val (name,tokens) = if second = "(" then
              let val head = get_token ()
              in if head = "_" then
                  let val name = get_token ()
                  in (name,[second,head,name]) end
                else (head,[second,head]) end
            else (second,[second])
          val typed = Option.isSome
            (Redblackmap.peek (tydict,symbol_key name))
      in (SOME index,typed,tokens) end
    end

  fun declared_sort_parsefn sort_name arity =
  let
    val nullary_ty = Type.mk_vartype ("'" ^ sort_name)
    val cache = ref (Redblackmap.mkDict (Lib.list_compare Type.compare))
    fun cached_ty args =
      case Redblackmap.peek (!cache, args) of
        SOME ty => ty
      | NONE =>
          let
            val ty = Type.gen_tyvar ()
          in
            cache := Redblackmap.insert (!cache, args, ty);
            ty
          end
    fun arity_mismatch actual =
      SmtLib_Theories.decline ("<" ^ sort_name ^ ">")
        ("declare-sort arity mismatch for '" ^ sort_name ^ "': expected " ^
         Int.toString arity ^ ", actual " ^ Int.toString actual)
  in
    fn token => fn indices => fn args =>
      if not (List.null indices) then
        SmtLib_Theories.decline ("<" ^ sort_name ^ ">")
          ("declare-sort arity mismatch for '" ^ sort_name ^
           "': expected no indices, actual " ^
           Int.toString (List.length indices))
      else if List.length args = arity then
        if arity = 0 then nullary_ty else cached_ty args
      else
        arity_mismatch (List.length args)
  end

  fun same_sort ty1 ty2 = Type.compare (ty1, ty2) = EQUAL

  fun int_to_real_expected expected actual =
    same_sort expected realSyntax.real_ty andalso same_sort actual intSyntax.int_ty

  fun coerce_int_arg_to_real arg =
    if same_sort (Term.type_of arg) intSyntax.int_ty then
      (intrealSyntax.mk_real_of_int arg, true)
    else
      (arg, false)

  fun coerce_int_args_to_real args =
    let
      val coerced = List.map coerce_int_arg_to_real args
    in
      (List.map Lib.fst coerced, List.exists Lib.snd coerced)
    end

  fun coerce_arg_to_expected expected arg =
    if int_to_real_expected expected (Term.type_of arg) then
      intrealSyntax.mk_real_of_int arg
    else
      arg

  fun coerce_args_to_expected domain args =
    ListPair.map (fn (expected, arg) => coerce_arg_to_expected expected arg)
      (domain, args)

  fun list_mk_comb_coerce_int_to_real tm domain args =
    Term.list_mk_comb (tm, coerce_args_to_expected domain args)

  fun t_with_term_args_raw_key dict marked_token key indices args =
    t_with_args_raw_key dict marked_token key indices args
    handle decline as SmtLib_Theories.ParseDecline _ =>
      let
        val (coerced_args, changed) = coerce_int_args_to_real args
      in
        if changed then
          (t_with_args_raw_key dict marked_token key indices coerced_args
           handle SmtLib_Theories.ParseDecline _ => raise decline)
        else
          raise decline
      end


  fun t_with_term_args_raw dict token indices args =
    t_with_term_args_raw_key dict token token indices args

  fun t_with_term_args dict token indices args =
    t_with_term_args_raw dict token indices args
    handle SmtLib_Theories.ParseDecline exn => raise exn

  fun t_with_term_args_key dict marked_token key indices args =
    t_with_term_args_raw_key dict marked_token key indices args
    handle SmtLib_Theories.ParseDecline exn => raise exn

  (***************************************************************************)
  (* type-specific parsing functions                                         *)
  (***************************************************************************)

  fun parse_indexed_type get_token dict : Type.hol_type list -> Type.hol_type =
  let
    (* returns all tokens before the next ")" *)
    fun get_tokens acc =
    let
      val token = get_token ()
    in
      if token = ")" then
        List.rev acc
      else
        get_tokens (token :: acc)
    end
  in
    case get_tokens [] of
      [] => raise ERR "parse_indexed_type" "'_' immediately followed by ')'"
    | hd::tl =>
        t_with_args dict hd (List.map (numSyntax.mk_numeral o
          Library.parse_arbnum) tl)
  end

  fun parse_type_operands_with_key symbol_key get_token tydict acc
      : Type.hol_type list =
  let
    val token = get_token ()
  in
    if token = ")" then
      List.rev acc
    else
      let
        (* operands don't take arguments *)
        val operand = parse_type_aux_with_key symbol_key get_token tydict
          token []
      in
        parse_type_operands_with_key symbol_key get_token tydict
          (operand :: acc)
      end
  end

  and parse_compound_type_with_key symbol_key get_token tydict
      (token : string) : Type.hol_type =
  let
    val headfn = parse_type_aux_with_key symbol_key get_token tydict token
    fun ordinary tokens =
      headfn (parse_type_operands_with_key symbol_key
        (Library.undo_look_ahead tokens get_token) tydict [])
  in
    (* A proof parser can distinguish Z3's `(Seq Char)` from a sequence of
       the otherwise equal `(_ BitVec 18)` only while the lexical `Char`
       spelling remains visible.  Dictionaries that care may install the
       private `Seq Char` entry; all other grammars retain ordinary parsing. *)
    if token = "Seq" then
      let
        val first = get_token ()
        val close = get_token ()
      in
        if first = "Char" andalso close = ")" then
          let val char_ty = parse_type_aux_with_key symbol_key get_token
              tydict first [] in
            (t_with_args_raw tydict "Seq Char" [] [char_ty]
             handle SmtLib_Theories.ParseDecline _ =>
               ordinary [first, close])
          end
        else ordinary [first, close]
      end
    else
      headfn (parse_type_operands_with_key symbol_key get_token tydict [])
  end

  and parse_indexed_or_compound_type_with_key symbol_key get_token tydict
    : Type.hol_type list -> Type.hol_type =
  let
    val token = get_token ()
  in
    if token = "_" then
      parse_indexed_type get_token tydict
    else
      let
        val t = parse_compound_type_with_key symbol_key get_token tydict token
      in
        (* compounds don't take arguments *)
        fn [] => t
          | _ => raise ERR "parse_indexed_or_compound_type"
            "compound: no arguments expected"
      end
  end

  and parse_type_aux_with_key symbol_key get_token tydict (token : string)
    : Type.hol_type list -> Type.hol_type =
    if token = "(" then
      parse_indexed_or_compound_type_with_key symbol_key get_token tydict
    else
      fn args =>
        (t_with_args_raw_key tydict token (symbol_key token) [] args
         handle SmtLib_Theories.ParseDecline exn => raise exn)

  fun parse_type_with_key symbol_key get_token tydict : Type.hol_type =
    parse_type_aux_with_key symbol_key get_token tydict (get_token ()) []

  fun parse_type get_token tydict : Type.hol_type =
    parse_type_with_key Lib.I get_token tydict

  fun parse_type_list get_token tydict : Type.hol_type list =
  (
    Library.expect_token "(" (get_token ());
    parse_type_operands_with_key Lib.I get_token tydict []
  )

  (***************************************************************************)
  (* term-specific parsing functions                                         *)
  (***************************************************************************)

  (* Indices are numerals, except that the Unicode strings theory writes
     character indices as hexadecimal literals, as in '(_ char #x2A)'.
     Both forms are turned into a numeral here, so that no consumer of an
     index has to recover one from the token text. *)
  fun index_numeral_term token =
  let
    fun radix from_string =
      let
        fun bad () =
          raise ERR "index_numeral_term"
            ("index numeral expected, but '" ^ token ^ "' found")
      in
        from_string (String.extract (token, 2, NONE))
        (* Moscow ML's Arbnum implementation throws Option.Option on error,
           while Poly/ML's throws the Fail exception *)
        handle Option.Option => bad ()
             | Fail _ => bad ()
      end
    val value =
      if String.isPrefix "#x" token then radix Arbnum.fromHexString
      else if String.isPrefix "#b" token then radix Arbnum.fromBinString
      else Library.parse_arbnum token
  in
    intSyntax.term_of_int (Arbint.fromNat value)
  end

  fun parse_indexed_term cfg get_token (tydict, tmdict)
    : Term.term list -> Term.term =
  let
    val head = get_token ()

    (* returns all terms corresponding to the indices *)
    fun get_indices acc =
    let
      val token = get_token ()
      val get_token' = Library.undo_look_ahead [token] get_token
      fun parse_index () =
        index_numeral_term token
        handle Feedback.HOL_ERR _ =>
          parse_term_with_cfg cfg get_token' (tydict, tmdict)
          handle Feedback.HOL_ERR _ =>
            Term.mk_var
              (proof_symbol_text token, Type.mk_vartype "'smtlib_index")
    in
      if token = ")" then
        List.rev acc
      else
        get_indices (parse_index () :: acc)
    end
  in
    t_with_term_args tmdict head (get_indices [])
  end

  and parse_var_bindings cfg get_token (tydict, tmdict)
    : (string * string * Term.term) list =
  let
    val _ = Library.expect_token "(" (get_token ())
    fun aux acc =
    let
      val token = get_token ()
    in
      if token = ")" then
        List.rev acc
      else
        let
          val _ = Library.expect_token "(" token
          val marked_symbol = get_token ()
          val _ = Option.isSome (proof_string_token marked_symbol) andalso
            raise ERR "parse_var_bindings"
              "string literal used as a let binding name"
          val key = (#symbol_key cfg) marked_symbol
          val name = proof_symbol_text marked_symbol
          val term = parse_term_with_cfg cfg get_token (tydict, tmdict)
          val _ = Library.expect_token ")" (get_token ())
        in
          aux ((key, name, term) :: acc)
        end
    end
  in
    aux []
  end

  and parse_let_term cfg get_token (tydict, tmdict) : Term.term =
  let
    val bindings = parse_var_bindings cfg get_token (tydict, tmdict)
    val bindings = List.map
      (fn (key, name, term) =>
        (key, (#mk_bound_var cfg) (name, Term.type_of term), term)) bindings
    val tmdict = (#mk_let_bindings cfg) ((tydict, tmdict), bindings)
    val body = parse_term_with_cfg cfg get_token (tydict, tmdict)
    val _ = Library.expect_token ")" (get_token ())
  in
    (#mk_let cfg) (bindings, body)
  end

  and parse_sorted_vars cfg get_token tydict
      : (string * string * Type.hol_type) list =
  let
    val _ = Library.expect_token "(" (get_token ())
    fun aux acc =
    let
      val token = get_token ()
    in
      if token = ")" then
        List.rev acc
      else
        let
          val _ = Library.expect_token "(" token
          val marked_symbol = get_token ()
          val _ = Option.isSome (proof_string_token marked_symbol) andalso
            raise ERR "parse_sorted_vars"
              "string literal used as a bound-variable name"
          val key = (#symbol_key cfg) marked_symbol
          val name = proof_symbol_text marked_symbol
          val typ = parse_type_with_key (#type_symbol_key cfg) get_token tydict
          val _ = Library.expect_token ")" (get_token ())
        in
          aux ((key, name, typ) :: acc)
        end
    end
  in
    aux []
  end

  and parse_binder_term cfg get_token (tydict, tmdict) name mk_binder
      : Term.term =
  let
    (* CVC's CPC printer represents a binder list as ``(@list @t1 ...)``.
       This is deliberately accepted only for the explicit marker; ordinary
       SMT-LIB binders continue through [parse_sorted_vars].  The referenced
       entries must already be terms in the current dictionary and, crucially,
       must be HOL variables. *)
    val binder_open = get_token ()
    val binder_head = get_token ()
    val (vars, cpc_binders, get_token) =
      if binder_open = "(" andalso binder_head = "@list" then
        let
          fun parse_vars acc =
            let val token = get_token () in
              if token = ")" then List.rev acc
              else
                let
                  val tm = parse_term_aux cfg get_token (tydict, tmdict)
                    token []
                  val _ = Term.is_var tm orelse
                    raise ERR "parse_binder_term"
                      "CPC @list binder contains a non-variable term"
                in parse_vars ((Lib.fst (Term.dest_var tm), tm) :: acc) end
            end
        in
          (parse_vars [], true, get_token)
        end
      else
        case #lookup_binder_list cfg binder_open of
          SOME binders =>
            let
              val _ = List.all Term.is_var binders orelse
                raise ERR "parse_binder_term"
                  "binder list contains a non-variable term"
            in
              (List.map (fn tm => (Lib.fst (Term.dest_var tm), tm)) binders,
               true, Library.undo_look_ahead [binder_head] get_token)
            end
        | NONE =>
            let
              val get_token = Library.undo_look_ahead
                [binder_open, binder_head] get_token
              val sorted_vars = parse_sorted_vars cfg get_token tydict
            in
              (List.map
                 (fn (key, name, typ) =>
                   (key, (#mk_bound_var cfg) (name, typ))) sorted_vars,
               false, get_token)
            end
    (* variables don't take arguments *)
    fun parsefn var token indices args =
      if List.null indices andalso List.null args then
        var
      else
        SmtLib_Theories.decline ("<" ^ Hol_pp.term_to_string var ^ ">")
          "wrong number of arguments"
    val tmdict = if cpc_binders then tmdict else
      List.foldl Library.extend_dict tmdict
        (List.map (Lib.apsnd parsefn) vars)
    val body = parse_term_with_cfg cfg get_token (tydict, tmdict)
    val _ = Library.expect_token ")" (get_token ())
    val term = mk_binder (List.map Lib.snd vars, body)
    val _ = (#record_binder_block cfg) (name, List.length vars, term)
  in
    term
  end

  and parse_annotated_term cfg get_token (tydict, tmdict) : Term.term =
  let
    val term = parse_term_with_cfg cfg get_token (tydict, tmdict)
    (* we ignore all attributes; since these can be S-expressions, we
       need to count parentheses *)
    fun parse_attributes n =
    let
      val token = get_token ()
    in
      if token = ")" then
        if n = 0 then () else parse_attributes (n - 1)
      else if token = "(" then
        parse_attributes (n + 1)
      else
        parse_attributes n
    end
  in
    parse_attributes 0;
    term
  end

  (* Z3 proofs use the ArraysEx constant-array spelling
       [((as const (Array I E)) e)].  Unlike a benchmark command, proof
     parsing does not run through the located AST typechecker, so recognize
     its qualified head directly and make the curried constant-array function
     which the enclosing application supplies with [e]. *)
  and parse_ascribed_term cfg get_token (tydict, tmdict) : Term.term =
  let
    (* These qualified constants are parsed directly, rather than through the
       source AST typechecker.  Keep the sort constructor spelling long
       enough to reject another function-shaped HOL representation. *)
    fun parse_qualified_type constructor description =
      let
        val open_paren = get_token ()
        val head = get_token ()
        val _ =
          if open_paren = "(" andalso head = constructor then ()
          else raise ERR "parse_ascribed_term"
            (description ^ " expects a " ^ constructor ^ " sort")
      in
        parse_type_with_key (#type_symbol_key cfg)
          (Library.undo_look_ahead [open_paren, head] get_token) tydict
      end
    val name = get_token ()
  in
    if name = "const" then
      let
        val array_ty = parse_qualified_type "Array" "Z3 const"
        val (domain, range) = Type.dom_rng array_ty
        val payload = Term.mk_var ("array_const_value", range)
        val index = Term.variant [payload]
          (Term.mk_var ("array_const_index", domain))
        val _ = Library.expect_token ")" (get_token ())
      in
        Term.mk_abs (payload, Term.mk_abs (index, payload))
      end
    else if name = "seq.empty" then
      let
        val sequence_ty = parse_qualified_type "Seq" "seq.empty"
        val smtstr_ty = Type.mk_thy_type {
          Thy = "smtstring", Tyop = "smtstr", Args = []
        }
        val empty =
          if listSyntax.is_list_type sequence_ty then
            listSyntax.mk_nil (listSyntax.dest_list_type sequence_ty)
          else if Type.compare (sequence_ty, smtstr_ty) = EQUAL then
            SmtLib_String_Literal.mk_string_term ""
          else
            raise ERR "parse_ascribed_term"
              "seq.empty expects a Seq sort"
        val _ = Library.expect_token ")" (get_token ())
      in
        empty
      end
    else if name = "set.empty" orelse name = "set.universe" then
      let
        val set_ty = parse_qualified_type "Set" name
        val _ =
          if pred_setSyntax.is_set_type set_ty then ()
          else raise ERR "parse_ascribed_term"
            (name ^ " expects a Set sort")
        val element = pred_setSyntax.dest_set_type set_ty
        val _ = Library.expect_token ")" (get_token ())
      in
        if name = "set.empty" then pred_setSyntax.mk_empty element
        else pred_setSyntax.mk_univ element
      end
    else if name = "bag.empty" then
      let
        val bag_ty = parse_qualified_type "Bag" "bag.empty"
        val _ =
          if bagSyntax.is_bag_ty bag_ty then ()
          else raise ERR "parse_ascribed_term"
            "bag.empty expects a Bag sort"
        val (element, _) = Type.dom_rng bag_ty
        val _ = Library.expect_token ")" (get_token ())
      in
        Term.inst [{redex = Type.alpha, residue = element}]
          bagSyntax.EMPTY_BAG_tm
      end
    else if name = "union" then
      let
        val array_ty = parse_qualified_type "Array" "Z3 union"
        val (_, range) = Type.dom_rng array_ty
        val _ = if range = Type.bool then () else
          raise ERR "parse_ascribed_term"
            "Z3 union expects an Array with Bool range"
        val left = Term.mk_var ("array_union_left", array_ty)
        val right = Term.mk_var ("array_union_right", array_ty)
        val _ = Library.expect_token ")" (get_token ())
      in
        Term.mk_abs (left, Term.mk_abs (right,
          pred_setSyntax.mk_union (left, right)))
      end
    else
      (* Preserve proof-dialect qualified identifiers already supplied by
         the Z3 dictionary, notably [(as seq.empty (Seq A))]. *)
      parse_compound_term cfg (Library.undo_look_ahead [name] get_token)
        (tydict, tmdict) "as"
  end

  and parse_term_operands cfg get_token (tydict, tmdict) acc : Term.term list =
  let
    val token = get_token ()
  in
    if token = ")" then
      List.rev acc
    else
      let
        (* operands don't take arguments *)
        val operand = parse_term_aux cfg get_token (tydict, tmdict) token []
      in
        parse_term_operands cfg get_token (tydict, tmdict) (operand :: acc)
      end
  end

  and parse_compound_term cfg get_token (tydict, tmdict) (token : string)
    : Term.term =
   let
    val headfn = parse_term_aux cfg get_token (tydict, tmdict) token
    val (index,typed,tokens) =
      if #parse_cpc_const cfg andalso token = "@const" andalso
          Option.isSome
          (Redblackmap.peek (tmdict,(#symbol_key cfg) token)) then
        cpc_const_sort_operand (#type_symbol_key cfg) tydict
          (fn first => parse_term_aux cfg get_token
            (tydict,tmdict) first []) get_token
      else (NONE,false,[])
    val next = Library.undo_look_ahead tokens get_token
    val operands = if typed then
        let
          val ty = parse_type_with_key (#type_symbol_key cfg) next tydict
          val _ = Library.expect_token ")" (next ())
        in [valOf index,Term.mk_var ("@cpc.sort",ty)] end
      else parse_term_operands cfg next (tydict,tmdict)
        (case index of NONE => [] | SOME value => [value])
  in
    headfn operands
  end

  and parse_indexed_or_compound_term cfg get_token (tydict, tmdict)
    : Term.term list -> Term.term =
  let
    val token = get_token ()
  in
    if token = "_" then
      parse_indexed_term cfg get_token (tydict, tmdict)
    else if token = "as" then
      let
        val t = parse_ascribed_term cfg get_token (tydict, tmdict)
        fun apply_const_array payload =
          let
            val (variable, body) = Term.dest_abs t
            val (index, _) = Term.dest_abs body
            val domain = Term.type_of index
            val range = Term.type_of variable
          in
            if range = Type.bool andalso Term.aconv payload boolSyntax.F then
              pred_setSyntax.mk_empty domain
            else if range = Type.bool andalso
                    Term.aconv payload boolSyntax.T then
              pred_setSyntax.mk_univ domain
            else Term.subst [{redex = variable, residue = payload}] body
          end
        fun is_const_array function =
          case Lib.total Term.dest_abs function of
            SOME (variable, body) =>
              (case Lib.total Term.dest_var variable of
                 SOME (name, _) => name = "array_const_value" andalso
                   Lib.can Term.dest_abs body
               | NONE => false)
          | NONE => false
        fun apply_one (argument, function) =
          case Lib.total Term.dest_abs function of
            SOME (variable, body) =>
              Term.subst [{redex = variable, residue = argument}] body
          | NONE => Term.mk_comb (function, argument)
      in
        fn [payload] =>
             if is_const_array t then apply_const_array payload
             else apply_one (payload, t)
          | args => List.foldl apply_one t args
      end
    else
      let
        val t = if token = "let" then
            parse_let_term cfg get_token (tydict, tmdict)
          else if token = "forall" then
            parse_binder_term cfg get_token (tydict, tmdict) "forall"
              boolSyntax.list_mk_forall
          else if token = "exists" then
            parse_binder_term cfg get_token (tydict, tmdict) "exists"
              boolSyntax.list_mk_exists
          else if token = "choice" andalso #parse_choice cfg then
            parse_binder_term cfg get_token (tydict, tmdict) "choice"
              (fn (vars, body) =>
                List.foldr (fn (v, acc) => boolSyntax.mk_select (v, acc))
                  body vars)
          (* Lambda parsing is enabled only for proof-certificate dialects;
             benchmark lambdas use the located AST typechecker.  Preserve the
             binder as a genuine HOL abstraction so bound variables cannot
             escape as free variables. *)
          else if token = "lambda" andalso #parse_lambda cfg then
            parse_binder_term cfg get_token (tydict, tmdict) "lambda"
              (fn (vars, body) => Term.list_mk_abs (vars, body))
          else if token = "!" then
            parse_annotated_term cfg get_token (tydict, tmdict)
          else
            parse_compound_term cfg get_token (tydict, tmdict) token
      in
        (* compounds don't take arguments *)
        fn [] => t
          | _ => raise ERR "parse_indexed_or_compound_term"
            "compound: no arguments expected"
      end
  end

  and parse_term_aux cfg get_token (tydict, tmdict) (token : string)
    : Term.term list -> Term.term =
    if token = "(" then
      parse_indexed_or_compound_term cfg get_token (tydict, tmdict)
    else
      t_with_term_args_key tmdict token ((#symbol_key cfg) token) []

  and parse_term_with_cfg cfg get_token (tydict, tmdict) : Term.term =
    parse_term_aux cfg get_token (tydict, tmdict) (get_token ()) []

  (* the SMT-LIB version of `mk_let_bindings` binds each name to a HOL4 variable
     with the same name *)
  fun smtlib_mk_let_bindings ((tydict, tmdict), bindings) : Term.term dict =
  let
    (* variables don't take arguments *)
    fun parsefn var token indices args =
      if List.null indices andalso List.null args then
        var
      else
        SmtLib_Theories.decline ("<" ^ Hol_pp.term_to_string var ^ ">")
          "wrong number of arguments"
  in
    List.foldl Library.extend_dict tmdict
      (List.map (fn (s, var, _) => (s, parsefn var)) bindings)
  end

  (* the SMT-LIB version of `mk_let` constructs a HOL4 `let` term *)
  fun smtlib_mk_let (bindings, body) : Term.term =
    pairSyntax.mk_anylet (List.map (fn (_, var, t) => (var, t)) bindings, body)

  val smtlib_cfg = {
    mk_let_bindings = smtlib_mk_let_bindings,
    mk_let = smtlib_mk_let,
    mk_bound_var = Term.mk_var,
    lookup_binder_list = fn _ => NONE,
    record_binder_block = fn _ => (),
    symbol_key = proof_symbol_text,
    type_symbol_key = Lib.I,
    parse_choice = false,
    parse_lambda = false,
    parse_cpc_const = false
  }

  val parse_term = parse_term_with_cfg smtlib_cfg

  fun parse_term_list get_token (tydict, tmdict) : Term.term list =
  (
    Library.expect_token "(" (get_token ());
    parse_term_operands smtlib_cfg get_token (tydict, tmdict) []
  )

  (***************************************************************************)
  (* Backend construction for proof-term parsers. The lexical/type grammar  *)
  (* is shared; graph dictionaries supply recipes or ID-based constructors. *)
  (***************************************************************************)

  local
    open SmtLib_GraphBackend
    structure B = SmtLib_GraphBackend
    structure C = SmtLib_ConstructorSyntax
  in

  fun construction_index_text (LiteralIndex term) = Hol_pp.term_to_string term
    | construction_index_text (SymbolIndex name) = Hol_pp.term_to_string
        (Term.mk_var (name,Type.mk_vartype "'smtlib_index"))
    | construction_index_text (ValueIndex (_, token)) =
        "<term index " ^ SmtResource.bounded_text 240 token ^ ">"
    | construction_index_text (LexicalIndex (_, token)) =
        construction_index_text (SymbolIndex (proof_symbol_text token))
    | construction_index_text (SourceIndex (_, {literal,diagnostic,...})) =
        (case !literal of SOME term => Hol_pp.term_to_string term
         | NONE => case !diagnostic of
             SOME describe => (case describe () of
                 SOME term => Hol_pp.term_to_string term
               | NONE => "<term index (>")
           | NONE => "<term index (>")

  fun apply_construction_symbol
      (cfg : ('a, 'limit) generic_construction_cfg) dictionary frame
      token indices arguments =
    let
      fun apply arguments = select_dictionary_entry
        (fn parse => parse frame) construction_index_text dictionary token
        ((#symbol_key cfg) token) indices arguments
      val result = apply arguments
        handle decline as SmtLib_Theories.ParseDecline _ =>
          let val (coerced, changed) = (#coerce_arguments cfg) frame arguments
          in if changed then
            (apply coerced handle SmtLib_Theories.ParseDecline _ =>
              raise decline)
          else raise decline end
    in result end
    handle SmtLib_Theories.ParseDecline exn => raise exn

  (* A recipe builder receives only types and admitted literal/symbol data.
     Semantic indices are extra typed operand holes, never expanded terms. *)
  fun construction_recipe_parsefn backend build frame token indices arguments =
    let
      fun index (SourceIndex (value,_), state) =
            index (ValueIndex (value,"("),state)
        | index (LexicalIndex pair, state) = index (ValueIndex pair,state)
        | index (LiteralIndex term, (descriptions, values, next)) =
            (RecipeLiteral term :: descriptions, values, next)
        | index (SymbolIndex name, (descriptions, values, next)) =
            (RecipeSymbol name :: descriptions, values, next)
        | index (ValueIndex (value, _), (descriptions, values, next)) =
            (RecipeOperand {position = next,
                            hol_type = B.type_of backend value}
               :: descriptions,
             value :: values, next + 1)
      val (descriptions, values, offset) = List.foldl index ([], [], 0) indices
      val operands = List.rev values @ arguments
      val recipe = build token
        {indices = List.rev descriptions,
         operand_types = List.map (B.type_of backend) operands,
         argument_offset = offset}
    in B.construct backend frame recipe operands end

  fun construction_value_parsefn backend value frame token indices arguments =
    if List.null indices then
      List.foldl (fn (argument, function) =>
        B.application backend frame (function, argument)) value arguments
    else SmtLib_Theories.decline token "source value does not take indices"

  (* Lexical bindings are nullary dictionary entries, not a separate
     rejection path. On applied/indexed uses they decline so older entries
     (including builtins and the literal catch-all) can still be tried.
     Record the successful lexical callback, including `_` fallback, rather
     than guessing its origin from the requested name. Keep values as backend
     operands; no native projection is needed. *)
  fun construction_scope_dictionary backend frame dictionary key value
      selected =
    let
      fun extend (key, value, dictionary) =
        Library.extend_dict
          ((key, fn _ => fn token => fn indices => fn arguments =>
            if List.null indices andalso List.null arguments then
              (selected := SOME (if key = "_" then "_" else token); value)
            else SmtLib_Theories.decline token "wrong number of arguments"),
           dictionary)
      val dictionary = case value of
          SOME value => extend (key, value, dictionary)
        | NONE => dictionary
    in
      if key = "_" then dictionary else
        if B.is_blocked backend frame "_" then
          (* Like a native nullary proof alias, block atomic fallback but
             let applied/indexed uses try the original dictionary parsers. *)
          case Redblackmap.peek (dictionary, "_") of NONE => dictionary
          | SOME callbacks => Redblackmap.insert (dictionary, "_",
              List.map (fn parse => fn frame => fn token => fn indices =>
                fn arguments =>
                  if null indices andalso null arguments then
                    raise ERR "parse_term" "proof binding is not a term"
                  else parse frame token indices arguments) callbacks)
        else case B.lookup backend frame "_" of
          SOME value => extend ("_", value, dictionary)
        | NONE => dictionary
    end

  (* Record source tokens, not substituted backend syntax. Only compound
     indices need this side channel. Lookahead is recorded on its first
     read, never when it is replayed from the local pending-token queue.
     Persistent tails let nested captures share the token/head histories. *)
  fun construction_binder_lookup lookup
      {backend,frame,symbol_key,type_symbol_key,index_limit,parse_choice,
       parse_lambda,parse_cpc_const,lookup_binder_list,record_binder_block,
       binder_reference,ascribed_symbol,coerce_arguments} =
    {backend=backend,frame=frame,symbol_key=symbol_key,
     type_symbol_key=type_symbol_key,index_limit=index_limit,
     parse_choice=parse_choice,parse_lambda=parse_lambda,
     parse_cpc_const=parse_cpc_const,
     lookup_binder_list=lookup,record_binder_block=record_binder_block,
     binder_reference=binder_reference,ascribed_symbol=ascribed_symbol,
     coerce_arguments=coerce_arguments}

  fun index_source_reader backend symbol_key type_symbol_key sorts
      parse_choice parse_lambda parse_cpc_const
      lookup_binder_list original_token =
    let
      val depth = ref 0
      val history = ref []
      val heads = ref []
      val binder_lists = ref []
      val lexical = ref NONE
      fun reversed_prefix tail pending =
        let
          fun collect pending reversed =
            if Portable.pointer_eq (tail,pending) then reversed
            else case pending of x::xs => collect xs (x::reversed)
              | [] => raise Fail "index source history"
        in collect pending [] end
      fun prefix [] pending = pending
        | prefix tail pending =
            let
              fun copy pending =
                if Portable.pointer_eq (tail,pending) then []
                else case pending of x::xs => x :: copy xs
                  | [] => raise Fail "index source history"
            in copy pending end
      fun get_token () =
        let val token = original_token ()
        in if !depth = 0 then () else history := token :: !history;
           token
        end
      fun record token indices arguments value selected =
        (lexical := selected;
         if !depth = 0 orelse not (null indices) orelse
            Option.isSome selected then ()
         else heads := (token,value,List.length arguments) :: !heads)
      fun lookup token =
        let val result = lookup_binder_list token in
          if !depth = 0 then () else
            Option.app (fn entries =>
              (* Invalid lists cannot yield a captured index source. *)
              if List.all Option.isSome entries then
                binder_lists := (token,List.map
                  (fn entry => let val ((_,name,ty),_) = valOf entry
                    in Term.mk_var (name,ty) end) entries) :: !binder_lists
              else ()) result;
          result
        end
      fun source frame token parse =
        let
          (* Capture backend kind before the parse can close the frame. *)
          val native = not (Option.isSome (B.frame_scope backend frame))
        in let
          val binding_type = B.binding_type_lookup backend frame
          val before_tokens = !history
          val before_heads = !heads
          val before_lists = !binder_lists
          val _ = depth := !depth + 1
          val result = Exn.capture
            (fn () => B.capture_index_callbacks backend parse) ()
          val after_tokens = !history
          val after_heads = !heads
          val after_lists = !binder_lists
          fun tokens () = token :: reversed_prefix before_tokens after_tokens
          val _ = depth := !depth - 1
          val _ = if !depth = 0 then
            (history := []; heads := []; binder_lists := []) else ()
          val (parsed,{last,callbacks}) = Exn.release result
          fun root (ConstructionOccurrence {role,token,children,...}) =
            case (role,children) of
              (ConstructionAnnotation,[child]) => root child
            | (ConstructionBinder {variables=[],...},[child]) => root child
            | _ => (case role of ConstructionLet _ => NONE
               | ConstructionBinder _ => NONE
               | ConstructionAscribed _ => NONE
               | _ => case last of
                   SOME (name,_,fixed) => if token=name then fixed else NONE
                 | NONE => NONE)
          val fixed = root parsed
          val source =
            {tokens=tokens,binding_type=binding_type,
             heads=fn () => prefix before_heads after_heads,
             callbacks=callbacks,sorts=sorts,
             symbol_key=symbol_key,
             type_symbol_key=type_symbol_key,parse_choice=parse_choice,
             parse_lambda=parse_lambda,parse_cpc_const=parse_cpc_const,
             binder_lists=fn () => prefix before_lists after_lists,
             fixed=fixed,literal=ref fixed,diagnostic=ref NONE}
        in (SourceIndex (construction_value parsed,source),SOME parsed,token)
        end handle B.IndexBinderError primary =>
          if B.failure_requires_propagation backend then raise primary
          else
            (* Native binders read their close before checking body type. *)
            (ignore (get_token ());
             (SymbolIndex (proof_symbol_text token),NONE,token))
        | B.IndexSyntaxError primary =>
          if B.failure_requires_propagation backend then raise primary
          else (SymbolIndex (proof_symbol_text token),NONE,token)
        | Feedback.HOL_ERR error =>
          if B.failure_requires_propagation backend then
            raise Feedback.HOL_ERR error
          else if Feedback.top_function_of error = "parse_indexed_term" andalso
             Feedback.message_of error =
               "index literal exceeds its bounded import contract" then
            raise Feedback.HOL_ERR error
          else if native orelse
             (Feedback.top_structure_of error = "Type" andalso
              Feedback.top_function_of error = "dom_rng") orelse
             List.exists (fn name => name=Feedback.top_structure_of error)
               ["SmtLib_Parser","SmtLib_Theories","Library"] then
            (SymbolIndex (proof_symbol_text token),NONE,token)
          else raise Feedback.HOL_ERR error
        end
      fun occurrence value role token children =
        let
          (* Reject at the same cursor as native mk_anylet: AFTER the LET's
             closing token, not inside the backend's alias construction. *)
          val _ = case role of ConstructionLet [] =>
              if !depth>0 andalso Option.isSome
                  (B.frame_scope backend (B.root backend)) then
                B.index_callback backend
                  (fn () => ignore (pairSyntax.mk_anylet ([],boolSyntax.T)))
              else ()
            | _ => ()
        in ConstructionOccurrence
          {value=value,role=role,token=token,children=children} end
    in {get_token=get_token,source=source,record=record,
        lexical=fn () => !lexical,
        lookup_binder_list=lookup,occurrence=occurrence} end

  (* Qualified builtins check the source constructor before looking up its
     arguments, just as parse_ascribed_term does for ordinary clients. *)
  fun construction_symbolic_index backend frame symbol_key symbolic head
      token =
    if Option.isSome (B.lookup backend frame (symbol_key token)) orelse
       (not (B.is_blocked backend frame "_") andalso
        Option.isSome (B.lookup backend frame "_")) then NONE
    else symbolic head token

  fun construction_lookup backend frame key indices arguments =
    if (not (null indices) orelse not (null arguments)) andalso
        B.is_blocked backend frame key then NONE
    else B.lookup backend frame key

  fun construction_qualified_constructor name = case name of
      "const" => SOME ("Array","Z3 const")
    | "union" => SOME ("Array","Z3 union")
    | "seq.empty" => SOME ("Seq",name)
    | "set.empty" => SOME ("Set",name)
    | "set.universe" => SOME ("Set",name)
    | "bag.empty" => SOME ("Bag",name)
    | _ => NONE

  fun construction_qualified_sort get_token name constructor =
    case construction_qualified_constructor name of NONE => ()
      | SOME (head,label) => if constructor = SOME head then () else
          (* parse_qualified_type reads both the opening token and head,
             even when the opening token is not "(". Preserve that cursor
             before index recovery resumes after this rejection. *)
          (if Option.isSome constructor then () else ignore (get_token ());
           raise ERR "parse_ascribed_term"
             (label ^ " expects a " ^ head ^ " sort"))

  (* Native qualification applies an abstraction by substitution, otherwise
     by mk_comb. Validate on typed atoms before applying shared backend values
     so malformed applications keep that first native error on either route. *)
  fun construction_apply_qualified backend frame occurrence function [] =
        function
    | construction_apply_qualified backend frame occurrence function arguments =
    let
      val spend = B.syntax_spend backend
      val single = case arguments of [_] => true | _ => false
      fun apply (argument,function) =
        let
          val _ = spend 4
          val hole = Term.genvar
            (B.type_of backend (construction_value (#1 argument)))
          val function_type =
            B.type_of backend (construction_value (#1 function))
          val abstraction = C.dest_abs spend (#2 function)
          val _ = B.index_callback backend (fn () =>
            case abstraction of SOME (variable,_) =>
              ignore (Term.subst [{redex=variable,residue=hole}] variable)
            | NONE => ignore (Term.mk_comb (Term.genvar function_type,hole)))
          (* The ordinary parser recognizes constant arrays by their exposed
             binder shape, even when a dictionary supplied the function. *)
          val literal = case abstraction of SOME (variable,body) =>
              if single andalso #1 (Term.dest_var variable) =
                  "array_const_value" andalso Term.type_of variable = Type.bool
              then (case C.dest_abs spend body of NONE => NONE
                | SOME (index,_) =>
                  if C.is_constant spend boolSyntax.F (#2 argument) then
                    SOME (pred_setSyntax.mk_empty (Term.type_of index))
                  else if C.is_constant spend boolSyntax.T (#2 argument) then
                    SOME (pred_setSyntax.mk_univ (Term.type_of index))
                  else NONE)
              else NONE
            | NONE => NONE
          val (value,source) = case literal of SOME term =>
              (B.literal backend frame term,C.native term)
            | NONE =>
              (B.application backend frame
                (construction_value (#1 function),
                 construction_value (#1 argument)),
               case abstraction of SOME (variable,body) =>
                   C.substitute spend [(variable,#2 argument)] body
                 | NONE => C.application (#2 function,#2 argument))
        in occurrence frame (SOME source) value
          ConstructionApplication "as" [function,argument] end
    in List.foldl apply function arguments end

  (* These checks precede the head's closing token and operand lookup, as
     in parse_ascribed_term. Construction callbacks run after the operands
     and therefore cannot own qualified-sort validation. *)
  fun construction_qualified_type name sort =
    let
      fun invalid head = raise ERR "parse_ascribed_term"
        (name ^ " expects a " ^ head ^ " sort")
    in
      if name = "const" then ignore (Type.dom_rng sort)
      else if name = "union" then
        let val (_,range) = Type.dom_rng sort
        in if range = Type.bool then () else
          raise ERR "parse_ascribed_term"
            "Z3 union expects an Array with Bool range" end
      else if name = "seq.empty" then
        if listSyntax.is_list_type sort orelse
           sort = Type.mk_thy_type
             {Thy="smtstring",Tyop="smtstr",Args=[]} then ()
        else invalid "Seq"
      else if name = "set.empty" orelse name = "set.universe" then
        if pred_setSyntax.is_set_type sort then () else invalid "Set"
      else if name = "bag.empty" then
        if bagSyntax.is_bag_ty sort then () else invalid "Bag"
      else ()
    end

  (* Recursive CPC binders validate only after all operands and the body.
     Defer exactly this identity failure, never parsing or resource errors. *)
  fun cpc_binder_option operand =
    SOME (operand ())
    handle error as Feedback.HOL_ERR detail =>
      if Feedback.top_structure_of detail = "SmtLib_Parser" andalso
         Feedback.top_function_of detail = "parse_binder_term" andalso
         Feedback.message_of detail =
           "CPC @list binder contains a non-variable term" then NONE
      else raise error

  (* A bounded native probe preserves kernel-specific validation order.
     A valid suffix needs only its rightmost type to expose body-type errors;
     no actual operand or body is realized. *)
  fun cpc_invalid_binder name rightmost_type body_type =
    let
      val variables = case rightmost_type of
          NONE => [boolSyntax.T]
        | SOME ty => [boolSyntax.T, Term.genvar ty]
      val body = Term.genvar body_type
      val _ = if name = "forall" then
          boolSyntax.list_mk_forall (variables, body)
        else if name = "exists" then
          boolSyntax.list_mk_exists (variables, body)
        else Term.list_mk_abs (variables, body)
    in raise ERR "parse_binder_term"
      "CPC @list binder contains a non-variable term" end

  (* Private binder identities close only private source atoms, never an
     ordinary lexical variable with the same printed name and type. *)
  fun construction_binder_source backend kind binders body =
    let
      fun binder (((_, name, ty), original), body) =
        let
          val _ = B.syntax_spend backend 1
          val variable = Term.mk_var (name, ty)
          val abstraction = case original of
              SOME _ => C.private_abstraction (B.syntax_spend backend)
                (variable, body)
            | NONE => C.abstraction (variable, body)
        in if kind = "lambda" then abstraction else
          let
            val _ = B.syntax_spend backend 2
            val operator = if kind = "forall" then boolSyntax.universal
              else if kind = "exists" then boolSyntax.existential
              else boolSyntax.select
            val operator = Term.inst
              [{redex = Type.alpha, residue = ty}] operator
          in C.application (C.native operator, abstraction) end
        end
    in List.foldr binder body binders end

  (* Source syntax belongs to a parse occurrence, not to its backend value:
     in particular two lexical aliases of one value remain two variables.
     Only the public tree is handed to the index callback machinery. *)
  fun construction_source_occurrence backend make frame supplied value role
      token (children : ('a construction_occurrence * C.syntax) list) =
    let
      val public = make value role token (List.map #1 children)
      val _ = B.syntax_spend backend 1
      val source = case supplied of
          SOME source => source
        | NONE => case (role, children) of
            (* Native mk_anylet rejects this before reaching metadata, and
               the index reader retains its own rejection cursor. Outside
               indices the graph backend accepts it as a body alias; there
               is no ordinary LET source to reconstruct in that case. *)
            (ConstructionLet [], [(_, body)]) => body
          | (ConstructionLet bindings, _) =>
              let
                val body = #2 (List.last children)
                val rhs = List.take (children, List.length bindings)
                val bindings = ListPair.map
                  (fn ((_, name), (_, source)) =>
                    (B.syntax_spend backend 4;
                     (Term.mk_var (name, C.type_of source), source)))
                  (bindings, rhs)
              in C.let_expression (bindings, body) end
          | (ConstructionBinder {kind, variables}, [(_, body)]) =>
              construction_binder_source backend kind
                (List.map (fn variable => (variable, NONE)) variables) body
          | (ConstructionAnnotation, [(_, source)]) => source
          | _ => B.source_syntax backend frame value
      val _ = case role of ConstructionBinder {kind,variables} =>
          B.record_source_binder backend (kind,List.length variables,source)
        | _ => ()
    in (public, source) end

  (* #source consumes/returns public occurrences. Keep the paired source
     across that call without changing its callback or recovery protocol. *)
  fun construction_source_index backend source frame token parse =
    let
      val parsed_source = ref NONE
      val (index, parsed, token) = source frame token (fn () =>
        let val (public, syntax) = parse ()
        in parsed_source := SOME syntax; public end)
    in case parsed of
        SOME public =>
          let val syntax = valOf (!parsed_source)
          in (index, SOME (public, syntax), token, syntax) end
      | NONE =>
          (B.syntax_spend backend 1;
           (index, NONE, token, C.variable (Term.mk_var
             (proof_symbol_text token, Type.mk_vartype "'smtlib_index"))))
    end

  (* One parser body for both index-limit contracts: admits decides whether
     a numeral index literal is within the caller's limit. *)
  fun parse_term_sourced_with_index_admission admits
      (cfg : ('a, 'limit) generic_construction_cfg) symbolic_index get_token
      (tydict, dictionary : 'a construction_dict) =
    let
      val backend = #backend cfg
      val reader = index_source_reader backend (#symbol_key cfg)
        (#type_symbol_key cfg) tydict (#parse_choice cfg)
        (#parse_lambda cfg) (#parse_cpc_const cfg)
        (#lookup_binder_list cfg) get_token
      val cfg = construction_binder_lookup (#lookup_binder_list reader) cfg
      val original_token = #get_token reader
      val pending_tokens = ref ([] : string list)
      fun get_token () = case !pending_tokens of
          token :: rest => (pending_tokens := rest; token)
        | [] => original_token ()
      fun unread tokens = pending_tokens := tokens @ !pending_tokens
      fun expect token = Library.expect_token token (get_token ())
      val construction_value = fn (public, _ : C.syntax) =>
        construction_value public
      val occurrence = construction_source_occurrence backend
        (#occurrence reader)
      fun apply frame token indices arguments role children =
        let
          val key = (#symbol_key cfg) token
          val sources =
            {indices = List.map (fn (_,_,_,source) => source) indices,
             arguments = List.map #2 arguments}
          val indices = List.map #1 indices
          val arguments = List.map construction_value arguments
          val selected = ref NONE
          val (value, source) = B.with_constructor_sources backend sources
            (fn () => case
                construction_lookup backend frame key indices arguments of
              SOME value =>
                if List.null indices andalso List.null arguments then
                  (selected := SOME token; value)
                else apply_construction_symbol cfg
                  (construction_scope_dictionary backend frame dictionary key
                    (SOME value) selected) frame token indices arguments
            | NONE => apply_construction_symbol cfg
                (construction_scope_dictionary backend frame dictionary key
                  NONE selected) frame token indices arguments)
          val _ = (#record reader) token indices arguments value (!selected)
          val source = case !selected of
              SOME name =>
                (B.syntax_spend backend 1;
                 SOME (C.variable (Term.mk_var
                   (proof_symbol_text name, B.type_of backend value))))
            | NONE => source
        in occurrence frame source value role token children end
        handle SmtLib_Theories.ParseDecline error => raise error
      fun resolved_index value token =
        case (#lexical reader) () of
          SOME name => LexicalIndex (value,name)
        | NONE => ValueIndex (value,token)
      fun bounded_index term =
        if admits term then LiteralIndex term
        else raise ERR "parse_indexed_term"
          "index literal exceeds its bounded import contract"
      fun symbolic_source name =
        (B.syntax_spend backend 1;
         C.variable (Term.mk_var (name, Type.mk_vartype "'smtlib_index")))
      fun index frame head "(" =
            construction_source_index backend (#source reader) frame "("
              (fn () => term_aux frame "(" [])
        | index frame head token =
        (* Native indices recognize numerals before consulting any lexical
           binding, including proof blockers with the same decoded name.
           Policy and Value carriers keep the same numeral-first rule. *)
        case Lib.total index_numeral_term token of
          SOME term =>
            let val index = bounded_index term
                val _ = B.syntax_spend backend 1
            in (index, NONE, token, C.native term) end
        | NONE => case construction_symbolic_index backend frame
            (#symbol_key cfg) symbolic_index head token of
          SOME name => (SymbolIndex name, NONE, token, symbolic_source name)
        | NONE =>
            (let val parsed = term_aux frame token []
                 val index = resolved_index (construction_value parsed) token
             in (index,SOME parsed,token,#2 parsed)
             end handle Feedback.HOL_ERR error =>
               if Feedback.top_structure_of error = "SmtLib_Parser" andalso
                  Feedback.top_function_of error = unknown_symbol_origin then
                 let val name = proof_symbol_text token
                 in (SymbolIndex name, NONE, token, symbolic_source name) end
               else raise Feedback.HOL_ERR error)
      and indices frame head accumulated =
        let val token = get_token () in
          if token = ")" then List.rev accumulated
          else indices frame head (index frame head token :: accumulated)
        end
      and operands frame accumulated =
        let val token = get_token () in
          if token = ")" then List.rev accumulated
          else operands frame (term_aux frame token [] :: accumulated)
        end
      and term frame = term_aux frame (get_token ()) []
      and term_aux frame token arguments =
        if token = "(" then (compound frame) arguments
        else apply frame token [] arguments ConstructionAtom arguments
      and compound frame =
        let val head = get_token () in
          if head = "_" then
            let val name = get_token ()
                val indices = indices frame name []
            in fn arguments => apply frame name indices arguments
              (ConstructionIndexed (List.map #3 indices))
              (List.mapPartial #2 indices @ arguments) end
          else if head = "as" then
            let
              val name = get_token ()
            in if Option.isSome (construction_qualified_constructor name) then
              let
                val first = get_token ()
                val (constructor, prefix) = if first = "(" then
                    let val constructor = get_token ()
                    in (SOME constructor, [first, constructor]) end
                  else (NONE, [first])
                val _ = construction_qualified_sort get_token name constructor
                val sort = parse_type_with_key (#type_symbol_key cfg)
                  (Library.undo_look_ahead prefix get_token) tydict
                val _ = construction_qualified_type name sort
                val _ = expect ")"
              in fn arguments =>
                let
                  val (value, source) = B.with_constructor_sources backend
                    {indices = [], arguments = List.map #2 arguments}
                    (fn () => (#ascribed_symbol cfg) frame
                      {name = name, constructor = constructor, sort = sort,
                       arguments = List.map construction_value arguments})
                in occurrence frame source value
                  (ConstructionAscribed {constructor = constructor, sort = sort})
                  name arguments end
              end
            else
              let
                (* Generic qualification follows ordinary compound parsing:
                   the identifier and sort spelling are TERM operands of the
                   dictionary's "as" entry, in that order. *)
                val _ = unread [name]
                val children = operands frame []
                val function = apply frame "as" [] children
                  ConstructionApplication children
              in construction_apply_qualified backend frame occurrence function
              end
            end
          else if #parse_cpc_const cfg andalso head = "@const" andalso
              Redblackmap.inDomain (dictionary,(#symbol_key cfg) head) then
            let
              val (number,typed,tokens) = cpc_const_sort_operand
                (#type_symbol_key cfg) tydict
                (fn first => term_aux frame first []) get_token
              val _ = unread tokens
              val value = if typed then
                let
                  val ty = parse_type_with_key (#type_symbol_key cfg)
                    get_token tydict
                  val _ = expect ")"
                  val marker = B.variable backend frame
                    SmtReplayGraph.Generated ("@cpc.sort",ty)
                  val metadata = occurrence frame
                    (SOME (C.variable (Term.mk_var ("@cpc.sort",ty))))
                    marker ConstructionAtom "@cpc.sort" []
                in apply frame head [] [valOf number,metadata]
                  ConstructionApplication [valOf number] end
              else
                let val children = operands frame
                      (case number of NONE => [] | SOME value => [value])
                in apply frame head [] children
                  ConstructionApplication children end
            in fn arguments => no_arguments arguments value end
          else if head = "@var" then
            let
              val token = get_token ()
              val name = case proof_string_token token of
                  SOME name => name | NONE => proof_symbol_text token
              val ty = parse_type_with_key (#type_symbol_key cfg)
                get_token tydict
              val _ = expect ")"
              val value = B.variable backend frame
                SmtReplayGraph.SolverFlexible (name, ty)
            in fn arguments => no_arguments arguments
              (occurrence frame (SOME (C.variable (Term.mk_var (name, ty))))
                value ConstructionAtom "@var" []) end
          else if head = "let" then
            let val value = let_term frame
            in fn arguments => no_arguments arguments value end
          else if head = "forall" orelse head = "exists" orelse
                  (head = "choice" andalso #parse_choice cfg) orelse
                  (head = "lambda" andalso #parse_lambda cfg) then
            let val value = binder_term frame head
            in fn arguments => no_arguments arguments value end
          else if head = "!" then
            let val value = annotated_term frame
            in fn arguments => no_arguments arguments value end
          else
            let
              (* Higher-order qualified heads remain constructors/functions
                 until their actual arguments have been parsed as IDs. *)
              val head_function = if head = "(" then compound frame
                else fn args => apply frame head [] args
                  ConstructionApplication args
              val arguments = operands frame []
              val value = head_function arguments
            in fn arguments => no_arguments arguments value end
        end
      and no_arguments [] value = value
        | no_arguments _ _ = raise ERR "parse_indexed_or_compound_term"
            "compound: no arguments expected"
      and let_term frame =
        let
          val _ = expect "("
          fun bindings accumulated =
            let val token = get_token () in
              if token = ")" then List.rev accumulated
              else
                let
                  val _ = Library.expect_token "(" token
                  val name = get_token ()
                  val _ = if Option.isSome (proof_string_token name) then
                    raise ERR "parse_var_bindings"
                      "string literal used as a let binding name" else ()
                  val value = term frame
                  val _ = expect ")"
                in bindings (((#symbol_key cfg) name, proof_symbol_text name,
                  value) :: accumulated) end
            end
          val entries = bindings []
          val parsed_body = ref
            (NONE : ('a construction_occurrence * C.syntax) option)
          val result = B.let_expression backend frame
            (List.map (fn (key, name, parsed) =>
              (key, name, fn _ => construction_value parsed)) entries)
            (fn child => let val parsed = term child in
              parsed_body := SOME parsed; construction_value parsed end)
          val _ = expect ")"
        in occurrence frame NONE result
          (ConstructionLet
            (List.map (fn (key, name, _) => (key, name)) entries))
          "let" (List.map #3 entries @ [valOf (!parsed_body)]) end
      and sorted_variables () =
        let
          val _ = expect "("
          fun variables accumulated =
            let val token = get_token () in
              if token = ")" then List.rev accumulated
              else
                let
                  val _ = Library.expect_token "(" token
                  val name = get_token ()
                  val _ = if Option.isSome (proof_string_token name) then
                    raise ERR "parse_sorted_vars"
                      "string literal used as a bound-variable name" else ()
                  val ty = parse_type_with_key (#type_symbol_key cfg)
                    get_token tydict
                  val _ = expect ")"
                in variables ((((#symbol_key cfg) name,
                  proof_symbol_text name, ty), NONE) :: accumulated) end
            end
        in variables [] end
      and binder_variables frame =
        let val first = get_token ()
            val second = get_token ()
        in
          if first = "(" andalso
             (second = "@list" orelse second = cpc_recursive_binders) then
            let
              val recursive = second = cpc_recursive_binders
              fun variables accumulated =
              let val token = get_token () in
                if token = ")" then List.rev accumulated
                else if not recursive andalso token <> "(" then variables
                  (SOME ((#binder_reference cfg) frame token) :: accumulated)
                else
                  let
                    (* Elaborate compound operands before checking identity.
                       Atomic names retain lexical LET binder semantics. *)
                    val parsed = term_aux frame token []
                    fun operand () = B.binder_operand backend frame
                      (#2 parsed) (construction_value parsed)
                    val variable = if recursive then cpc_binder_option operand
                      else SOME (operand ())
                  in variables (variable :: accumulated) end
              end
            in (variables [], true, recursive) end
          else if first = cpc_recursive_named_binders then
            (* The adapter resolves the alias before reading any body token.
               Invalid operands remain deferred until after body/close. *)
            (case (#lookup_binder_list cfg) second of
               SOME variables => (variables, true, true)
             | NONE => raise ERR "parse_binder_term"
                 "unresolved recursive CPC binder-list alias")
          else case (#lookup_binder_list cfg) first of
            SOME variables =>
              let val _ = List.all Option.isSome variables orelse
                    raise ERR "parse_binder_term"
                      "binder list contains a non-variable term"
              in (unread [second]; (variables, true, false)) end
          | NONE =>
              (unread [first, second];
               (List.map SOME (sorted_variables ()), false, false))
        end
      and binder_term frame name =
        let
          val (variables, cpc_names, recursive) = binder_variables frame
          val _ = if List.exists (not o Option.isSome) variables then
              let
                (* Native recursive parsing has not bound any operand yet. *)
                val body = term frame
                val _ = expect ")"
                val rightmost_type = Option.map
                  (fn ((_, _, ty), _) => ty) (List.last variables)
              in cpc_invalid_binder name rightmost_type
                (B.type_of backend (construction_value body)) end
            else ()
          val variables = List.map valOf variables
          val parsed_body = ref
            (NONE : ('a construction_occurrence * C.syntax) option)
          fun bind [] frame =
                let
                  val parsed = term frame
                  (* Recursive CPC checks the close before constructing
                     any abstraction or typed quantifier. Other readers
                     retain their existing staged/index error ordering. *)
                  val _ = if recursive then expect ")" else ()
                in parsed_body := SOME parsed; construction_value parsed end
            | bind (((key, printed, ty), original) :: rest) frame =
                let
                  (* CPC binder-list aliases bind the original lexical
                     variable name, while source metadata retains its proof
                     dictionary key. Sorted quoted binders keep marked keys. *)
                  val binding_key = if cpc_names then
                    (#symbol_key cfg) printed else key
                  val abstraction = B.abstraction_with_identity backend frame
                    {dictionary_binding = not cpc_names,
                     binder = ((binding_key, printed, ty), original)} (bind rest)
                in if name = "lambda" then abstraction else
                  let
                    val operator = if name = "forall" then boolSyntax.universal
                      else if name = "exists" then boolSyntax.existential
                      else boolSyntax.select
                    val operator = Term.inst
                      [{redex = Type.alpha, residue = ty}] operator
                  in B.application backend frame
                    (B.literal backend frame operator, abstraction) end
                end
          val result = bind variables frame
          val _ = if recursive then () else expect ")"
          val _ = (#record_binder_block cfg)
            (name, List.length variables, result)
          val body = valOf (!parsed_body)
          val source = construction_binder_source backend name variables
            (#2 body)
        in occurrence frame (SOME source) result
          (ConstructionBinder {kind = name, variables = List.map #1 variables})
          name [body] end
      and annotated_term frame =
        let
          val value = term frame
          fun skip depth =
            let val token = get_token () in
              if token = ")" then if depth = 0 then () else skip (depth - 1)
              else if token = "(" then skip (depth + 1)
              else skip depth
            end
          val _ = skip 0
        in occurrence frame NONE (construction_value value)
          ConstructionAnnotation "!" [value] end
    in term (#frame cfg) end

  fun parse_term_sourced_with_backend_and_indices
      (cfg : 'a construction_cfg) symbolic_index get_token dictionaries =
    parse_term_sourced_with_index_admission
      (Option.isSome o SmtReplayImport.bounded_raw_size (#index_limit cfg))
      cfg symbolic_index get_token dictionaries

  fun parse_term_sourced_with_policy_and_indices
      (cfg : 'a policy_construction_cfg) symbolic_index get_token
      dictionaries =
    parse_term_sourced_with_index_admission
      (Option.isSome o SmtReplayImport.raw_size_with_policy (#index_limit cfg))
      cfg symbolic_index get_token dictionaries

  end

  (* returns an extended 'tmdict' *)
  fun parse_declare_const_fun_with_type_key symbol_key parse_types get_token
      (tydict, tmdict : Term.term dict) =
  let
    val name = get_token ()
    val domain_types =
      if parse_types then
        (Library.expect_token "(" (get_token ());
         parse_type_operands_with_key symbol_key get_token tydict [])
      else
        []
    val range_type = parse_type_with_key symbol_key get_token tydict
    val _ = Library.expect_token ")" (get_token ())
    val tm = Term.mk_var (name,
      boolSyntax.list_mk_fun (domain_types, range_type))
    val args_count = List.length domain_types
    fun parsefn token indices args =
      if List.null indices andalso List.length args = args_count then
        list_mk_comb_coerce_int_to_real tm domain_types args
      else
        SmtLib_Theories.decline ("<" ^ name ^ ">") "wrong number of arguments"
  in
    (tm, Library.extend_dict ((name, parsefn), tmdict))
  end

  val parse_declare_const_fun = parse_declare_const_fun_with_type_key Lib.I
  val parse_declare_fun = parse_declare_const_fun true

  type assertion_frame = {
    tydict: Type.hol_type dict,
    tmdict: Term.term dict,
    assertions: Term.term list,
    named_assertions: (string * Term.term) list,
    local_definitions: Term.term list
  }

  type command_state = {
    logic: string,
    frames: assertion_frame list,
    queries: query_command list
  }

  fun parse_stack_count cmd NONE = 1
    | parse_stack_count cmd (SOME token) =
        (case Int.fromString token of
           SOME n =>
             if n < 0 then
               raise ERR cmd "stack count must be non-negative"
             else n
         | NONE => raise ERR cmd ("expected non-negative integer, got '" ^
             token ^ "'"))

  fun query_warning cmd msg =
    WARNING cmd ("parsed command is not meaningful in proof reconstruction " ^
      "mode: " ^ msg)

  fun empty_surface_flags () = SmtLib_Logics.empty_surface_flags

  fun legacy_result_of_state
    ({logic, tydict, tmdict, assertions, ...}: command_state_snapshot) =
    (logic, tydict, tmdict, assertions)

  (***************************************************************************)
  (* source-located typechecking and HOL term construction                    *)
  (***************************************************************************)

  datatype surface_sort =
      RigidSort of Type.hol_type
    | PolySort of Type.hol_type
    | ConstructorSort of Type.hol_type * surface_sort list
    | ArraySort of surface_sort * surface_sort
    | MapSort of int * surface_sort * surface_sort

  (* Store the number of domains left in this binder group. *)
  fun map_surface domains range =
    #2 (List.foldr (fn (domain, (rank, range)) =>
      (rank + 1, MapSort (rank, domain, range))) (1, range) domains)

  type surface_alias_table =
    (string, (string * Type.hol_type) list * surface_sort) Redblackmap.dict

  val empty_surface_aliases : surface_alias_table =
    Redblackmap.mkDict String.compare
  val surface_aliases = ThreadCell.new (fn () => empty_surface_aliases)
  val surface_alias_frames =
    ThreadCell.new (fn () => ([] : surface_alias_table list))

  fun with_shadowed_surface_aliases names f =
    let
      fun remove (name, aliases) =
        case Redblackmap.peek (aliases, name) of
          NONE => aliases
        | SOME _ => #1 (Redblackmap.remove (aliases, name))
      val aliases = List.foldl remove (!(surface_aliases ())) names
    in
      Portable.with_flag (surface_aliases (), aliases) f ()
    end

  fun is_set_surface surface =
    case surface of
      ConstructorSort (ty, _) => pred_setSyntax.is_set_type ty
    | _ => false

  fun z3_array_surface true (ArraySort (domain, range)) =
        MapSort (1, domain, range)
    | z3_array_surface true (surface as ConstructorSort (ty, [domain])) =
        if pred_setSyntax.is_set_type ty then
          MapSort (1, domain, RigidSort Type.bool)
        else surface
    | z3_array_surface _ surface = surface

  fun is_bag_surface surface =
    case surface of
      ConstructorSort (ty, _) => bagSyntax.is_bag_ty ty
    | _ => false

  (* The HOL Set bridge represents cvc5 sets by finite HOL predicates. *)
  fun nested_collection_surface surface =
    let
      fun contains surface =
        is_set_surface surface orelse is_bag_surface surface orelse
        (case surface of
           ConstructorSort (_, args) => List.exists contains args
         | ArraySort (index, element) => contains index orelse contains element
         | MapSort (_, domain, range) => contains domain orelse contains range
         | _ => false)
    in
      case surface of
        ConstructorSort (_, args) => List.exists contains args
      | ArraySort (index, element) => contains index orelse contains element
      | MapSort (_, domain, range) => contains domain orelse contains range
      | _ => false
    end

  fun reject_nested_cvc5_collection context _ surface =
    if #solver context = SOME "cvc5" andalso nested_collection_surface surface
    then raise ERR "typecheck_definition"
      "nested cvc5 Set/Bag sorts are unsupported"
    else ()

  fun finite_cvc5_set_element_type ty =
    Type.compare (ty, Type.bool) = EQUAL orelse
    (Lib.can wordsSyntax.dest_word_type ty andalso
     Lib.can fcpSyntax.dest_numeric_type (wordsSyntax.dest_word_type ty))

  fun finite_cvc5_set_surface surface =
    case surface of
      ConstructorSort (ty, _) =>
        pred_setSyntax.is_set_type ty andalso
        finite_cvc5_set_element_type (pred_setSyntax.dest_set_type ty)
    | RigidSort ty =>
        pred_setSyntax.is_set_type ty andalso
        finite_cvc5_set_element_type (pred_setSyntax.dest_set_type ty)
    | _ => false

  fun finite_cvc5_binder_surface surface =
    let
      fun finite ty =
        finite_cvc5_set_element_type ty orelse
        (pred_setSyntax.is_set_type ty andalso
         finite_cvc5_set_element_type (pred_setSyntax.dest_set_type ty))
    in
      case surface of
        ConstructorSort (ty, _) => finite ty
      | RigidSort ty => finite ty
      | _ => false
    end

  datatype signature_origin =
    DeclaredSymbol | LocalBinding | PlaceholderConstructor

  datatype application_form =
    MapApplication | LocalApplication | GroupedSelect

  type function_signature = {
    tm: Term.term,
    domain: Type.hol_type list,
    domain_surface: surface_sort list,
    range: Type.hol_type,
    range_surface: surface_sort,
    origin: signature_origin
  }

  type function_signature_dict =
    (string, function_signature list) Redblackmap.dict

  type typecheck_frame = {
    tydict: Type.hol_type dict,
    tmdict: Term.term dict,
    sigdict: function_signature_dict,
    finite_sets: Term.term list,
    assertions: Term.term list,
    named_assertions: (string * Term.term) list,
    local_definitions: Term.term list
  }

  type typecheck_state = {
    logic: string,
    frames: typecheck_frame list,
    queries: query_command list,
    surface_flags: surface_flags ref
  }

  type metadata_index =
    (string, SmtLib_Theories.symbol_metadata list) Redblackmap.dict

  type typecheck_context = {
    description: string,
    solver: string option,
    surface_flags: surface_flags ref,
    metadata_index: metadata_index,
    record_underscore_apply: source_span -> unit
  }

  datatype surface_event =
      ArrowSortUsed
    | LambdaUsed
    | ApplyOperatorUsed
    | PartialApplicationUsed

  datatype checked_term =
    CheckedTerm of {
      term: Term.term,
      sort: Type.hol_type,
      surface_sort: surface_sort
    }

  datatype checked_match_branch =
      CheckedMatchConstructor of {
        smt_name: string,
        hol_name: string,
        constructor: Term.term,
        pattern: Term.term,
        body: checked_term,
        loc: source_span
      }
    | CheckedMatchDefault of {
        var: Term.term,
        body: checked_term,
        loc: source_span
      }

  fun checked_term_with_surface_sort surface_sort t =
    CheckedTerm {term = t, sort = Term.type_of t, surface_sort = surface_sort}
  fun checked_term_of t =
    let val sort = Term.type_of t
    in CheckedTerm {term = t, sort = sort, surface_sort = RigidSort sort} end
  fun checked_term (CheckedTerm {term, ...}) = term
  fun checked_sort (CheckedTerm {sort, ...}) = sort
  fun checked_surface_sort (CheckedTerm {surface_sort, ...}) = surface_sort

  fun surface_sort_type surface_sort =
    case surface_sort of
      RigidSort ty => ty
    | PolySort ty => ty
    | ConstructorSort (ty, _) => ty
    | MapSort (_, domain, range) =>
        Type.--> (surface_sort_type domain, surface_sort_type range)
    | ArraySort (index, element) =>
        Type.--> (surface_sort_type index, surface_sort_type element)

  (* Z3 identifies String with (Seq Unicode).  Their HOL encodings differ
     (:smtstr versus :num list), so retain that surface alias explicitly
     while checking applications such as String [seq.nth]/[seq.unit]. *)
  val smtstr_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "smtstr", Args = []}
  fun unicode_sequence_sort ty element =
    listSyntax.is_list_type ty andalso
    Type.compare (element, numSyntax.num) = EQUAL

  fun string_seq_unicode_alias left right =
    case (left, right) of
      (RigidSort left_ty, ConstructorSort (right_ty, [RigidSort element])) =>
        Type.compare (left_ty, smtstr_ty) = EQUAL andalso
        unicode_sequence_sort right_ty element
    | (ConstructorSort (left_ty, [RigidSort element]), RigidSort right_ty) =>
        unicode_sequence_sort left_ty element andalso
        Type.compare (right_ty, smtstr_ty) = EQUAL
    | _ => false

  fun surface_sort_matches {z3, string_alias} left right =
    let
      fun pairs (d, r) (d', r') =
        matches (d, d') andalso matches (r, r')
      and matches (expected, actual) =
        (string_alias andalso string_seq_unicode_alias expected actual) orelse
        (case (z3_array_surface z3 expected, z3_array_surface z3 actual) of
           (PolySort _, _) => true
         | (RigidSort expected_ty, RigidSort actual_ty) =>
             same_sort expected_ty actual_ty orelse
             int_to_real_expected expected_ty actual_ty
         | (ConstructorSort (expected_ty, expected_args),
            ConstructorSort (actual_ty, actual_args)) =>
             Lib.can (Type.match_type expected_ty) actual_ty andalso
             ListPair.allEq matches (expected_args, actual_args)
         | (MapSort (k, d, r), MapSort (k', d', r')) =>
             (not z3 orelse k = k') andalso pairs (d, r) (d', r')
         | (ArraySort left, ArraySort right) => pairs left right
         | _ => false)
    in
      matches (left, right)
    end

  fun surface_sort_compatible (context : typecheck_context) =
    surface_sort_matches {z3 = #solver context = SOME "Z3", string_alias = false}

  fun dialect_sorts_equivalent (context : typecheck_context) left right =
    let
      val z3 = #solver context = SOME "Z3"
      val matches = surface_sort_matches {z3 = z3, string_alias = z3}
    in
      (not z3 andalso string_seq_unicode_alias left right) orelse
      matches left right orelse matches right left
    end

  (* The index/element pair of anything the target dialect treats as an
     array. *)
  fun array_index_element (context : typecheck_context) surface =
    let val z3 = #solver context = SOME "Z3" in
      case z3_array_surface z3 surface of
        ArraySort (index, element) => SOME (index, element)
      | MapSort (1, domain, range) => if z3 then SOME (domain, range) else NONE
      | _ => NONE
    end

  fun surface_bindings z3 (expected, actual) =
    let
      val bindings = surface_bindings z3
      fun pair_bindings (domain, range) (actual_domain, actual_range) =
        bindings (domain, actual_domain) @ bindings (range, actual_range)
    in
      case (z3_array_surface z3 expected, z3_array_surface z3 actual) of
        (PolySort ty, _) => [(ty, actual)]
      | (ConstructorSort (_, expected_args),
         ConstructorSort (_, actual_args)) =>
          List.concat
            (ListPair.map bindings (expected_args, actual_args))
      | (MapSort (_, d, r), MapSort (_, d', r')) =>
          pair_bindings (d, r) (d', r')
      | (ArraySort left, ArraySort right) => pair_bindings left right
      | (ArraySort left, MapSort (1, d, r)) => pair_bindings left (d, r)
      | (MapSort (1, d, r), ArraySort right) => pair_bindings (d, r) right
      | _ => []
    end

  fun instantiate_surface_sort_with bindings subst surface_sort =
    case surface_sort of
      PolySort ty =>
        (* An unbound polymorphic position stays polymorphic: it never
           claimed a surface structure, so collapsing it to 'RigidSort'
           would assert that it is atomic and reject a structured term of
           the very same sort. *)
        (case List.find (fn (template, _) => same_sort template ty) bindings of
           SOME (_, actual) => actual
         | NONE => PolySort (Type.type_subst subst ty))
    | ConstructorSort (ty, args) =>
        ConstructorSort (Type.type_subst subst ty,
          List.map (instantiate_surface_sort_with bindings subst) args)
    | MapSort (rank, domain, range) =>
        MapSort (rank, instantiate_surface_sort_with bindings subst domain,
          instantiate_surface_sort_with bindings subst range)
    | ArraySort (index, element) =>
        ArraySort (instantiate_surface_sort_with bindings subst index,
          instantiate_surface_sort_with bindings subst element)
    | RigidSort ty => RigidSort ty

  fun instantiate_surface_sort subst surface_sort =
    instantiate_surface_sort_with [] subst surface_sort

  fun surface_component_of_type ty surface_sort =
    if same_sort ty (surface_sort_type surface_sort) then SOME surface_sort
    else
      case surface_sort of
        ConstructorSort (_, args) =>
          Lib.get_first (surface_component_of_type ty) args
      | MapSort (_, domain, range) =>
          Lib.get_first (surface_component_of_type ty) [domain, range]
      | ArraySort (index, element) =>
          Lib.get_first (surface_component_of_type ty) [index, element]
      | _ => NONE

  fun type_to_string ty = Hol_pp.type_to_string ty

  fun sort_list_to_string tys =
    "[" ^ String.concatWith ", " (List.map type_to_string tys) ^ "]"

  (* Index the term-kind symbol metadata by name for a logic dictionary. *)
  fun build_metadata_index dictionary_metadata =
    List.foldl
      (fn (metadata as {kind, name, ...}
             : SmtLib_Theories.symbol_metadata, index) =>
        if kind = "term" then
          Redblackmap.insert
            (index, name,
             metadata ::
               Option.getOpt (Redblackmap.peek (index, name), []))
        else
          index)
      (Redblackmap.mkDict String.compare)
      dictionary_metadata

  fun command_context solver surface_flags metadata_index
      record_underscore_apply command =
    {
      description = "command '" ^ command ^ "'",
      solver = solver,
      surface_flags = surface_flags,
      metadata_index = metadata_index,
      record_underscore_apply = record_underscore_apply
    } : typecheck_context

  fun metadata_has_term
      ({metadata_index, ...}: typecheck_context) predicate name =
    case Redblackmap.peek (metadata_index, name) of
      NONE => false
    | SOME entries =>
        List.exists (fn {attributes, ...} => predicate attributes) entries

  fun indexed_term_family context name =
    metadata_has_term context (fn attributes => #indexed attributes) name

  fun apply_operator_available
      ({solver, metadata_index, ...}: typecheck_context) operator =
    if solver = SOME "Z3" then false
    else
      case Redblackmap.peek (metadata_index, operator) of
        NONE => false
      | SOME entries =>
          List.exists (fn {theory, ...} => theory = "HO-Core") entries

  (* Each surface flag is a monotone (false -> true) marker.  OR the current
     value with whether this event targets the flag, so the record is rebuilt
     once with no field copied verbatim across branches. *)
  fun note_surface_event
      ({surface_flags, ...}: typecheck_context) event =
    let
      val {arrow_sort_used, lambda_used, apply_operator_used,
        partial_application_used} = !surface_flags
    in
      surface_flags := {
        arrow_sort_used = arrow_sort_used orelse event = ArrowSortUsed,
        lambda_used = lambda_used orelse event = LambdaUsed,
        apply_operator_used =
          apply_operator_used orelse event = ApplyOperatorUsed,
        partial_application_used =
          partial_application_used orelse event = PartialApplicationUsed
      }
    end

  fun note_arrow_sort_used context =
    note_surface_event context ArrowSortUsed

  fun type_error fn_name ({description, ...}: typecheck_context) loc expected
      actual detail =
    let
      val expected_s =
        case expected of NONE => "" | SOME ty => ", expected sort " ^
          type_to_string ty
      val actual_s =
        case actual of NONE => "" | SOME ty => ", actual sort " ^
          type_to_string ty
    in
      raise ERR fn_name
        ("invalid SMT-LIB input at " ^ source_span_to_string loc ^
         " in " ^ description ^ expected_s ^ actual_s ^ ": " ^ detail)
    end

  fun expect_checked_sort fn_name context loc expected checked =
    if checked_sort checked = expected then
      checked_term checked
    else
      type_error fn_name context loc (SOME expected) (SOME (checked_sort checked))
        "sort mismatch"

  fun expect_checked_surface_sort fn_name context loc expected_ty
      expected_surface checked =
    if checked_sort checked = expected_ty andalso
       surface_sort_compatible context expected_surface
         (checked_surface_sort checked) then
      checked_term checked
    else
      type_error fn_name context loc (SOME expected_ty)
        (SOME (checked_sort checked)) "surface sort mismatch"

  fun located_string_node x = node_of x

  fun typecheck_frame_tydict ({tydict, ...}: typecheck_frame) = tydict
  fun typecheck_frame_tmdict ({tmdict, ...}: typecheck_frame) = tmdict
  fun typecheck_frame_sigdict ({sigdict, ...}: typecheck_frame) = sigdict
  fun typecheck_frame_finite_sets ({finite_sets, ...}: typecheck_frame) =
    finite_sets
  fun typecheck_frame_assertions ({assertions, ...}: typecheck_frame) = assertions
  fun typecheck_frame_named_assertions ({named_assertions, ...}: typecheck_frame) =
    named_assertions
  fun typecheck_frame_local_definitions ({local_definitions, ...}: typecheck_frame) =
    local_definitions

  fun empty_sigdict () : function_signature_dict =
    Redblackmap.mkDict String.compare

  fun mk_typecheck_frame tydict tmdict sigdict = {
    tydict = tydict,
    tmdict = tmdict,
    sigdict = sigdict,
    finite_sets = [],
    assertions = [],
    named_assertions = [],
    local_definitions = []
  }

  fun current_typecheck_frame ({frames, ...}: typecheck_state) =
    case frames of
      frame :: _ => frame
    | [] => raise ERR "current_typecheck_frame" "empty assertion stack"

  fun current_typecheck_dicts state =
    let val frame = current_typecheck_frame state
    in
      (typecheck_frame_tydict frame, typecheck_frame_tmdict frame,
       typecheck_frame_sigdict frame)
    end

  fun update_current_typecheck_frame f
      ({logic, frames, queries, surface_flags}: typecheck_state) =
    case frames of
      frame :: rest =>
        {logic = logic, frames = f frame :: rest, queries = queries,
         surface_flags = surface_flags}
    | [] => raise ERR "update_current_typecheck_frame" "empty assertion stack"

  fun update_current_typecheck_dicts (tydict, tmdict, sigdict) state =
    update_current_typecheck_frame
      (fn frame => {
        tydict = tydict,
        tmdict = tmdict,
        sigdict = sigdict,
        finite_sets = typecheck_frame_finite_sets frame,
        assertions = typecheck_frame_assertions frame,
        named_assertions = typecheck_frame_named_assertions frame,
        local_definitions = typecheck_frame_local_definitions frame
      }) state

  fun add_typechecked_assertion assertion name state =
    update_current_typecheck_frame
      (fn frame => {
        tydict = typecheck_frame_tydict frame,
        tmdict = typecheck_frame_tmdict frame,
        sigdict = typecheck_frame_sigdict frame,
        finite_sets = typecheck_frame_finite_sets frame,
        assertions = assertion :: typecheck_frame_assertions frame,
        named_assertions =
          (case name of
             NONE => typecheck_frame_named_assertions frame
           | SOME n => (n, assertion) :: typecheck_frame_named_assertions frame),
        local_definitions = typecheck_frame_local_definitions frame
      }) state

  fun add_typechecked_definition assertion state =
    update_current_typecheck_frame
      (fn frame => {
        tydict = typecheck_frame_tydict frame,
        tmdict = typecheck_frame_tmdict frame,
        sigdict = typecheck_frame_sigdict frame,
        finite_sets = typecheck_frame_finite_sets frame,
        assertions = typecheck_frame_assertions frame,
        named_assertions = typecheck_frame_named_assertions frame,
        local_definitions = assertion :: typecheck_frame_local_definitions frame
      }) state

  fun add_typechecked_query query
      ({logic, frames, queries, surface_flags}: typecheck_state) =
    {logic = logic, frames = frames, queries = query :: queries,
     surface_flags = surface_flags}

  fun finite_bag_term bag_tm =
    Term.mk_comb
      (Term.mk_thy_const {Thy = "bag", Name = "FINITE_BAG",
        Ty = Type.--> (Term.type_of bag_tm, Type.bool)}, bag_tm)

  (* A cvc5 collection result is finite only for finite collection arguments.
     The native Set/Bag sorts otherwise collapse HOL's arbitrary predicates
     and multiplicity functions to a stronger problem. *)
  fun add_typechecked_finite_set set_tm domain domain_surface state =
    let
      fun mk_vars _ [] = []
        | mk_vars index (ty :: tys) =
            Term.mk_var ("finite_set_arg" ^ Int.toString index, ty) ::
            mk_vars (index + 1) tys
      val vars = mk_vars 0 domain
      fun guard (var, surface) =
        if is_set_surface surface then SOME (pred_setSyntax.mk_finite var)
        else if is_bag_surface surface then SOME (finite_bag_term var)
        else NONE
      val guards = List.mapPartial guard (ListPair.zip (vars, domain_surface))
      val result = pred_setSyntax.mk_finite (Term.list_mk_comb (set_tm, vars))
      val finite = boolSyntax.list_mk_forall
        (vars, case guards of [] => result
         | _ => boolSyntax.mk_imp (boolSyntax.list_mk_conj guards, result))
    in
      update_current_typecheck_frame
        (fn frame => {
          tydict = typecheck_frame_tydict frame,
          tmdict = typecheck_frame_tmdict frame,
          sigdict = typecheck_frame_sigdict frame,
          finite_sets = finite :: typecheck_frame_finite_sets frame,
          assertions = typecheck_frame_assertions frame,
          named_assertions = typecheck_frame_named_assertions frame,
          local_definitions = typecheck_frame_local_definitions frame
        }) state
    end

  fun add_typechecked_finite_bag bag_tm domain domain_surface state =
    let
      fun mk_vars _ [] = []
        | mk_vars index (ty :: tys) =
            Term.mk_var ("finite_bag_arg" ^ Int.toString index, ty) ::
            mk_vars (index + 1) tys
      val vars = mk_vars 0 domain
      fun guard (var, surface) =
        if is_set_surface surface then SOME (pred_setSyntax.mk_finite var)
        else if is_bag_surface surface then SOME (finite_bag_term var)
        else NONE
      val guards = List.mapPartial guard (ListPair.zip (vars, domain_surface))
      val result = finite_bag_term (Term.list_mk_comb (bag_tm, vars))
      val finite = boolSyntax.list_mk_forall
        (vars, case guards of [] => result
         | _ => boolSyntax.mk_imp (boolSyntax.list_mk_conj guards, result))
    in
      update_current_typecheck_frame
        (fn frame => {
          tydict = typecheck_frame_tydict frame,
          tmdict = typecheck_frame_tmdict frame,
          sigdict = typecheck_frame_sigdict frame,
          finite_sets = finite :: typecheck_frame_finite_sets frame,
          assertions = typecheck_frame_assertions frame,
          named_assertions = typecheck_frame_named_assertions frame,
          local_definitions = typecheck_frame_local_definitions frame
        }) state
    end

  fun active_typechecked_assertions ({frames, ...}: typecheck_state) =
    List.concat
      (List.map
        (List.rev o typecheck_frame_assertions)
        (List.rev frames))

  fun active_typechecked_named_assertions ({frames, ...}: typecheck_state) =
    List.concat
      (List.map (List.rev o typecheck_frame_named_assertions) (List.rev frames))

  fun active_typechecked_finite_sets ({frames, ...}: typecheck_state) =
    List.concat
      (List.map (List.rev o typecheck_frame_finite_sets) (List.rev frames))

  fun active_typechecked_local_definitions ({frames, ...}: typecheck_state) =
    List.concat
      (List.map (List.rev o typecheck_frame_local_definitions) (List.rev frames))

  fun typechecked_query_snapshots () =
    let
      (* Share the flattened lists between checks. Dictionary changes can
         replace the top frame without changing any snapshot payload. *)
      val previous = ref NONE
      fun snapshot state =
        case !previous of
          SOME active => active
        | NONE =>
            let
              val active = (active_typechecked_assertions state,
                active_typechecked_local_definitions state,
                active_typechecked_finite_sets state)
            in previous := SOME active; active end
      fun check_sat state assumptions =
        let
          val (assertions, local_definitions, transfer_hypotheses) =
            snapshot state
        in
          QueryCheckSat {
            assumptions = assumptions,
            assertions = assertions,
            local_definitions = local_definitions,
            transfer_hypotheses = transfer_hypotheses
          }
        end
      fun same_payloads (old_frame :: old_rest, new_frame :: new_rest) =
            Portable.pointer_eq (old_rest, new_rest) andalso
            Portable.pointer_eq (typecheck_frame_assertions old_frame,
              typecheck_frame_assertions new_frame) andalso
            Portable.pointer_eq (typecheck_frame_local_definitions old_frame,
              typecheck_frame_local_definitions new_frame) andalso
            Portable.pointer_eq (typecheck_frame_finite_sets old_frame,
              typecheck_frame_finite_sets new_frame)
        | same_payloads _ = false
      (* Empty scopes do not contribute to the assertion snapshot. Follow
         only the changed side of a push or pop to the shared stack tail. *)
      fun added_empty_frames original frames =
        Portable.pointer_eq (original, frames) orelse
        case frames of
          frame :: rest =>
            List.null (typecheck_frame_assertions frame) andalso
            List.null (typecheck_frame_local_definitions frame) andalso
            List.null (typecheck_frame_finite_sets frame) andalso
            added_empty_frames original rest
        | [] => false
      fun discard_retired command (old: typecheck_state option,
                                   next: typecheck_state option) =
        case (!previous, old, next) of
          (NONE, _, _) => ()
        | (SOME _, SOME {frames = before_frames, ...},
                   SOME {frames = after_frames, ...}) =>
            if Portable.pointer_eq (before_frames, after_frames) orelse
               (case node_of command of
                  CmdPush _ => added_empty_frames before_frames after_frames
                | CmdPop _ => added_empty_frames after_frames before_frames
                | _ => same_payloads (before_frames, after_frames))
            then ()
            else previous := NONE
        | _ => previous := NONE
    in
      (check_sat, discard_retired)
    end

  val reset_logic_prefix = "__HOLSMT_RESET__:"

  fun reset_logic logic = reset_logic_prefix ^ logic

  fun is_reset_logic logic = String.isPrefix reset_logic_prefix logic

  fun visible_logic logic =
    if is_reset_logic logic then
      String.extract (logic, String.size reset_logic_prefix, NONE)
    else logic

  fun has_active_typecheck_state state =
    case state of
      SOME {logic, ...} => not (is_reset_logic logic)
    | NONE => false

  fun new_typecheck_state_with_queries logic tydict tmdict queries =
    {logic = logic,
     frames = [mk_typecheck_frame tydict tmdict (empty_sigdict ())],
     queries = queries,
     surface_flags = ref (empty_surface_flags ())}

  fun dest_typecheck_state cmd (SOME (x as {logic, ...})) =
        if is_reset_logic logic then
          raise ERR "typecheck_script"
            ("received " ^ cmd ^ " before set-logic")
        else x
    | dest_typecheck_state cmd NONE =
        raise ERR "typecheck_script" ("received " ^ cmd ^ " before set-logic")

  fun finalize_typecheck_state cmd state : command_state_snapshot =
  let
    val command_state as {logic, queries, surface_flags, ...} =
      (case state of
         SOME x => x
       | NONE =>
           raise ERR "typecheck_script"
             ("received " ^ cmd ^ " before set-logic"))
    val (tydict, tmdict, _) = current_typecheck_dicts command_state
  in
    {logic = visible_logic logic,
     tydict = tydict,
     tmdict = tmdict,
     assertions = active_typechecked_assertions command_state,
     named_assertions = active_typechecked_named_assertions command_state,
     local_definitions = active_typechecked_local_definitions command_state,
     queries = List.rev queries,
     surface_flags = !surface_flags}
  end

  fun push_typecheck_frames 0 state = state
    | push_typecheck_frames n
        ({logic, frames, queries, surface_flags}: typecheck_state) =
        let
          val top = current_typecheck_frame
            {logic = logic, frames = frames, queries = queries,
             surface_flags = surface_flags}
          val frame = mk_typecheck_frame
            (typecheck_frame_tydict top)
            (typecheck_frame_tmdict top)
            (typecheck_frame_sigdict top)
        in
          surface_alias_frames () :=
            !(surface_aliases ()) :: !(surface_alias_frames ());
          push_typecheck_frames (n - 1)
            {logic = logic, frames = frame :: frames, queries = queries,
             surface_flags = surface_flags}
        end

  fun pop_typecheck_frames 0 state = state
    | pop_typecheck_frames n
        ({logic, frames, queries, surface_flags}: typecheck_state) =
        (case frames of
           _ :: rest =>
             if List.null rest then
               raise ERR "pop" "pop scope underflow: cannot pop the base assertion scope"
             else
               let
                 val _ =
                   case !(surface_alias_frames ()) of
                     aliases :: older =>
                       (surface_aliases () := aliases;
                        surface_alias_frames () := older)
                   | [] => raise ERR "pop" "surface alias scope underflow"
               in
                 pop_typecheck_frames (n - 1)
                   {logic = logic, frames = rest, queries = queries,
                    surface_flags = surface_flags}
               end
         | [] => raise ERR "pop" "empty assertion stack")

  fun reset_typecheck_assertions
      ({logic, frames, queries, surface_flags}: typecheck_state) =
    let
      fun reset_frame frame = {
        tydict = typecheck_frame_tydict frame,
        tmdict = typecheck_frame_tmdict frame,
        sigdict = typecheck_frame_sigdict frame,
        finite_sets = typecheck_frame_finite_sets frame,
        assertions = [],
        named_assertions = [],
        local_definitions = typecheck_frame_local_definitions frame
      }
    in
      {logic = logic,
       frames = List.map reset_frame frames,
       queries = queries,
       surface_flags = surface_flags}
    end

  fun require_z3_select fn_name context loc =
    if #solver context = SOME "Z3" andalso
       not (metadata_has_term context (fn _ => true) "select") then
      type_error fn_name context loc NONE NONE
        "ArraysEx select is unavailable in the selected logic"
    else ()

  fun select_term (context : typecheck_context) surface (array, index)
      array_select =
    if #solver context <> SOME "cvc5" andalso is_set_surface surface then
      pred_setSyntax.mk_in (index, array)
    else array_select (array, index)

  fun add_signature name sig_entry sigdict =
    Library.extend_dict ((name, sig_entry), sigdict)

  fun peek_signatures (sigdict, name) =
    SOME (Redblackmap.find (sigdict, name))
    handle Redblackmap.NotFound => NONE

  fun reject_duplicate_signature context loc name domain range sigdict =
    case peek_signatures (sigdict, name) of
      NONE => ()
    | SOME _ =>
        type_error "reject_duplicate_signature" context loc NONE NONE
          ("duplicate declaration for symbol '" ^ name ^ "'")

  fun reject_duplicate_definition context loc name sigdict =
    case peek_signatures (sigdict, name) of
      NONE => ()
    | SOME _ =>
        type_error "reject_duplicate_definition" context loc NONE NONE
          ("duplicate define-const/define-fun declaration for symbol '" ^
           name ^ "'")

  fun make_decl_parsefn name tm args_count token indices args =
    if List.null indices andalso List.length args = args_count then
      Term.list_mk_comb (tm, args)
    else
      SmtLib_Theories.decline ("<" ^ name ^ ">") "wrong number of arguments"

  fun add_value_signature_with_surface name domain domain_surface range
      range_surface (tmdict, sigdict) =
    let
      val tm = Term.mk_var (name, boolSyntax.list_mk_fun (domain, range))
      val parsefn = make_decl_parsefn name tm (List.length domain)
      val tmdict = Library.extend_dict ((name, parsefn), tmdict)
      val sigdict = add_signature name
        {tm = tm, domain = domain, domain_surface = domain_surface,
         range = range, range_surface = range_surface,
         origin = DeclaredSymbol} sigdict
    in
      (tm, tmdict, sigdict)
    end

  fun add_term_signature origin name tm domain domain_surface range
      range_surface (tmdict, sigdict) =
    let
      val parsefn = make_decl_parsefn name tm (List.length domain)
      val tmdict = Library.extend_dict ((name, parsefn), tmdict)
      val sigdict = add_signature name
        {tm = tm, domain = domain, domain_surface = domain_surface,
         range = range, range_surface = range_surface,
         origin = origin} sigdict
    in
      (tmdict, sigdict)
    end

  val add_value_term_signature_with_surface = add_term_signature DeclaredSymbol

  fun add_local_signature ((name, var, surface), env) =
    add_term_signature LocalBinding name var [] [] (Term.type_of var)
      surface env

  datatype checked_sort_tree =
    CheckedSort of Type.hol_type * checked_sort_tree list

  fun index_term_from_ast check term_ast =
    case node_of term_ast of
      TermIdentifier token =>
        (index_numeral_term token
         handle Feedback.HOL_ERR _ =>
           (checked_term (check ())
            handle Feedback.HOL_ERR _ =>
              Term.mk_var (token, Type.mk_vartype "'smtlib_index")))
    | _ => checked_term (check ())

  and typecheck_sort context tydict sort_ast =
    typecheck_sort_with (List.map (typecheck_sort context tydict))
      context tydict sort_ast

  and typecheck_sort_with arg_sorts context tydict sort_ast =
    let
      fun array_sort_arity loc actual =
        type_error "typecheck_sort" context loc NONE NONE
          ("ArraysEx Array sort arity mismatch: expected exactly two " ^
           "sort arguments (Index and Element), actual sort argument " ^
           "count " ^ Int.toString actual)
      fun function_sort loc args =
        let
          val sorts = arg_sorts args
          val function_ty =
            SmtLib_Theories.function_ty sorts
            handle Feedback.HOL_ERR holerr =>
              type_error "typecheck_sort" context loc NONE NONE
                (Feedback.message_of holerr)
          val _ = note_arrow_sort_used context
        in
          function_ty
        end
      fun parse_index name_loc indices args =
        let
          val token = located_string_node name_loc
          val idx_terms = List.map
            (fn idx =>
              numSyntax.mk_numeral
                (Library.parse_arbnum (located_string_node idx))
              handle Feedback.HOL_ERR _ =>
                type_error "typecheck_sort" context (loc_of idx) NONE NONE
                  ("invalid sort index '" ^ located_string_node idx ^ "'"))
            indices
        in
          t_with_args tydict token idx_terms args
          handle Feedback.HOL_ERR holerr =>
            type_error "typecheck_sort" context (loc_of sort_ast) NONE NONE
              (Feedback.message_of holerr)
        end
    in
      case node_of sort_ast of
        SortIdentifier name =>
          if name = "Array" then
            array_sort_arity (loc_of sort_ast) 0
          else
            (t_with_args tydict name [] []
             handle Feedback.HOL_ERR holerr =>
               type_error "typecheck_sort" context (loc_of sort_ast) NONE NONE
                 (Feedback.message_of holerr))
      | SortIndexed (name, indices) =>
          parse_index name indices []
      | SortApply (head, args) =>
          if located_string_node head = "->" then
            function_sort (loc_of sort_ast) args
          else if located_string_node head = "Array" andalso
                  List.length args <> 2 then
            array_sort_arity (loc_of sort_ast) (List.length args)
          else
            (t_with_args tydict (located_string_node head) []
               (arg_sorts args)
             handle Feedback.HOL_ERR holerr =>
               type_error "typecheck_sort" context (loc_of sort_ast) NONE NONE
                 (Feedback.message_of holerr))
    end

  and instantiate_alias_surface params args surface =
    case ListPair.zip (params, args) of
      [] => surface
    | bindings =>
        let
          val type_subst = List.map (fn ((_, param), arg) =>
            {redex = param, residue = surface_sort_type arg}) bindings
          fun leaf ty original =
            case List.find (fn ((_, param), _) => same_sort param ty)
                bindings of
              SOME (_, arg) => arg
            | NONE => original
          fun subst surface =
            case surface of
              PolySort ty => leaf ty surface
            | RigidSort ty => leaf ty surface
            | ConstructorSort (ty, children) =>
                ConstructorSort (Type.type_subst type_subst ty,
                  List.map subst children)
            | ArraySort (index, element) =>
                ArraySort (subst index, subst element)
            | MapSort (rank, domain, range) =>
                MapSort (rank, subst domain, subst range)
        in
          subst surface
        end

  and typecheck_sort_tree context tydict ast =
    let
      val children = ref []
      fun arg_sorts args =
        let val checked = List.map (typecheck_sort_tree context tydict) args
        in
          children := checked;
          List.map (fn CheckedSort (ty, _) => ty) checked
        end
      val ty = typecheck_sort_with arg_sorts context tydict ast
    in
      CheckedSort (ty, !children)
    end

  and surface_sort_of_checked_ast context tydict checked sort_ast =
    let
      (* A constructor validates its complete sort before its surface
         children are elaborated. Retain those child types for that pass. *)
      fun checked_type checked ast =
        case checked of
          NONE => typecheck_sort context tydict ast
        | SOME (CheckedSort (ty, _)) => ty

      fun surface checked ast =
        let
          fun surfaces checked args =
            case checked of
              NONE => List.map (surface NONE) args
            | SOME (CheckedSort (_, children)) =>
                ListPair.mapEq (fn (child, arg) => surface (SOME child) arg)
                  (children, args)
        in
          case node_of ast of
            SortIdentifier name =>
              (case Redblackmap.peek (!(surface_aliases ()), name) of
                 SOME (params, body) =>
                   instantiate_alias_surface params [] body
               | NONE => RigidSort (checked_type checked ast))
          | SortApply (head, args) =>
              let val name = located_string_node head in
                if name = "->" andalso List.length args >= 2 then
                  let val (domains, range) =
                    Lib.front_last (surfaces checked args)
                  in map_surface domains range end
                else if name = "Array" andalso List.length args = 2 then
                  (case surfaces checked args of
                     [index, element] => ArraySort (index, element)
                   | _ => raise ERR "surface_sort_of_ast"
                       "impossible Array arity")
                else
                  case Redblackmap.peek (!(surface_aliases ()), name) of
                    SOME (params, body) =>
                      instantiate_alias_surface params
                        (surfaces checked args) body
                  | NONE =>
                      let
                        val tree as CheckedSort (ty, _) =
                          case checked of
                            NONE => typecheck_sort_tree context tydict ast
                          | SOME tree => tree
                      in ConstructorSort (ty, surfaces (SOME tree) args) end
              end
          | _ => RigidSort (checked_type checked ast)
        end
    in
      surface checked sort_ast
    end

  and surface_sort_of_ast context tydict sort_ast =
    surface_sort_of_checked_ast context tydict NONE sort_ast

  and typecheck_sort_and_surface context tydict sort_ast =
    let val tree as CheckedSort (ty, _) =
      typecheck_sort_tree context tydict sort_ast
    in
      (ty, surface_sort_of_checked_ast context tydict (SOME tree) sort_ast)
    end

  (* Typecheck a `SortedVar` into its bound HOL variable together with the
     surface sort of its declared type; used by binders, lambdas, and the
     define-fun family. *)
  and checked_sorted_var context tydict sorted_var =
    let
      val SortedVar (name, sort) = node_of sorted_var
      val (ty, surface_sort) = typecheck_sort_and_surface context tydict sort
      val name = located_string_node name
      val _ =
        if #solver context = SOME "cvc5" andalso
           nested_collection_surface surface_sort then
          type_error "checked_sorted_var" context (loc_of sorted_var)
            NONE NONE "nested cvc5 Set/Bag sorts are unsupported"
        else ()
    in
      (name, Term.mk_var (name, ty), surface_sort)
    end

  and instantiate_signature context arg_sorts arg_surface
      ({tm, domain, domain_surface, range, range_surface, ...}
         : function_signature) =
    let
      val _ = ListPair.allEq
        (fn (expected, actual) =>
          dialect_sorts_equivalent context expected actual)
        (domain_surface, arg_surface) orelse raise Match
      val surface_subst = List.concat
        (ListPair.map (surface_bindings (#solver context = SOME "Z3"))
          (domain_surface, arg_surface))
      val _ =
        List.all
          (fn (template, actual) =>
            List.all
              (fn (other_template, other_actual) =>
                not (same_sort template other_template) orelse
                dialect_sorts_equivalent context actual other_actual)
              surface_subst)
          surface_subst orelse raise Match
      fun match_one ((expected, actual), subst) =
        let
          val expected = Type.type_subst subst expected
          val actual =
            if int_to_real_expected expected actual then realSyntax.real_ty
            else actual
          val more = Type.match_type expected actual
        in
          more @ subst
        end
      val subst = List.foldl match_one [] (ListPair.zip (domain, arg_sorts))
    in
      SOME {tm = Term.inst subst tm,
        domain = List.map (Type.type_subst subst) domain,
        domain_surface = List.map
          (instantiate_surface_sort_with surface_subst subst) domain_surface,
        range = Type.type_subst subst range,
        range_surface =
          instantiate_surface_sort_with surface_subst subst range_surface}
    end
    handle Feedback.HOL_ERR _ => NONE
         | Match => NONE

  and apply_checked_args form fn_name context loc detail head args =
    let
      val z3 = #solver context = SOME "Z3"
      val _ =
        if not z3 then ()
        else
          case form of
            LocalApplication => require_z3_select fn_name context loc
          | GroupedSelect => ()
          | MapApplication =>
              type_error fn_name context loc NONE NONE
                "higher-order application is unavailable in Z3"
      fun apply_one position remaining rator arg =
        let
          val rator_sort = checked_sort rator
          val rator_surface = checked_surface_sort rator
          fun not_callable () =
            type_error fn_name context loc NONE (SOME rator_sort)
              (detail ^ " expected a map-sorted term before argument " ^
               Int.toString position)
          val (domain_surface, range_surface) =
            case z3_array_surface z3 rator_surface of
              MapSort (rank, domain, range) =>
                if z3 andalso remaining < rank then
                  type_error fn_name context loc NONE (SOME rator_sort)
                    (detail ^ " cannot partially apply a Z3 binder group")
                else if z3 andalso rank > 1 andalso form <> GroupedSelect then
                  type_error fn_name context loc NONE (SOME rator_sort)
                    (detail ^ " requires select for a multi-binder Z3 group")
                else (domain, range)
            | _ => not_callable ()
          val (domain, _) = Type.dom_rng rator_sort
          val arg_sort = checked_sort arg
          val match_sort =
            if int_to_real_expected domain arg_sort then domain else arg_sort
          val subst =
            Type.match_type domain match_sort
            handle Feedback.HOL_ERR _ =>
              type_error fn_name context loc (SOME domain) (SOME arg_sort)
                (detail ^ " argument " ^ Int.toString position ^
                 " sort mismatch")
          val _ =
            if surface_sort_compatible context domain_surface
                (checked_surface_sort arg) then ()
            else
              type_error fn_name context loc (SOME domain) (SOME arg_sort)
                (detail ^ " argument " ^ Int.toString position ^
                 " sort mismatch")
          val rator_term = Term.inst subst (checked_term rator)
          val (inst_domain, _) = Type.dom_rng (Term.type_of rator_term)
          val arg_term = coerce_arg_to_expected inst_domain (checked_term arg)
        in
          checked_term_with_surface_sort
            (instantiate_surface_sort subst range_surface)
            (select_term context rator_surface (rator_term, arg_term)
              Term.mk_comb)
        end
      fun loop _ _ rator [] = rator
        | loop position remaining rator (arg :: rest) =
            loop (position + 1) (remaining - 1)
              (apply_one position remaining rator arg) rest
      val result = loop 1 (List.length args) head args
      val _ =
        if not z3 andalso not (List.null args) andalso
           (case checked_surface_sort result of MapSort _ => true | _ => false)
        then note_surface_event context PartialApplicationUsed
        else ()
    in
      result
    end

  and function_signature_mismatch_detail name arg_sorts signatures =
    let
      val arity = List.length arg_sorts
      val arity_match =
        List.find
          (fn {domain, ...}: function_signature =>
            List.length domain = arity)
          signatures
    in
      case arity_match of
        NONE =>
          "function arity mismatch: wrong number of arguments for '" ^ name ^
          "': actual sorts " ^
          sort_list_to_string arg_sorts
      | SOME {domain, ...} =>
          "argument sort mismatch for '" ^ name ^ "': expected sorts " ^
          sort_list_to_string domain ^ ", actual sorts " ^
          sort_list_to_string arg_sorts
    end

  and apply_user_signature fn_name context loc name args
      (signatures: function_signature list) =
    let
      val arg_terms = List.map checked_term args
      val arg_sorts = List.map checked_sort args
      val arg_surface = List.map checked_surface_sort args
      val arity = List.length args
      val z3 = #solver context = SOME "Z3"
      val signatures =
        case signatures of
          (binding as {origin = LocalBinding, ...}) :: _ =>
            if z3 then [binding] else signatures
        | _ => signatures
      fun search [] matching_arity = (NONE, matching_arity)
        | search ((candidate : function_signature) :: rest) matching_arity =
            if List.length (#domain candidate) <> arity then
              search rest matching_arity
            else
              case instantiate_signature context arg_sorts arg_surface
                  candidate of
                NONE => search rest true
              | some => (some, true)
      val (exact, matching_arity) = search signatures false
      fun ranked_underapplication ({domain, ...}: function_signature) =
        arity < List.length domain
      fun mismatch () =
        let
          val actual =
            case arg_sorts of [] => NONE | ty :: _ => SOME ty
          val expected =
            case signatures of
              {domain = ty :: _, ...} :: _ => SOME ty
            | {range, domain = [], ...} :: _ => SOME range
            | _ => NONE
        in
          type_error fn_name context loc expected actual
            (function_signature_mismatch_detail name arg_sorts signatures)
        end
    in
      case exact of
        SOME {tm, domain, range, range_surface, ...} =>
          CheckedTerm {
            term = list_mk_comb_coerce_int_to_real tm domain arg_terms,
            sort = range,
            surface_sort = range_surface
          }
      | NONE =>
          if matching_arity then mismatch ()
          else
            (case if z3 then NONE
                  else List.find
                    (fn {domain = [], range_surface = MapSort _, ...} => true
                      | _ => false) signatures of
               SOME {tm, range, range_surface, ...} =>
                 apply_checked_args MapApplication fn_name context loc
                   ("application of '" ^ name ^ "'")
                   (CheckedTerm {
                     term = tm,
                     sort = range,
                     surface_sort = range_surface
                   }) args
             | NONE =>
                 (case List.find ranked_underapplication signatures of
                    SOME {domain, ...} =>
                      type_error fn_name context loc NONE NONE
                        ("function symbol '" ^ name ^ "' of rank " ^
                         Int.toString (List.length domain) ^
                         " cannot be partially applied; wrap it in a " ^
                         "lambda (SMT-LIB 2.7 §3.9)")
                  | NONE => mismatch ()))
    end

  and apply_symbol fn_name context loc (_, tmdict, sigdict)
      name indices args =
    apply_symbol_using t_with_term_args_raw fn_name context loc
      (tmdict, peek_signatures (sigdict, name)) name indices args

  and apply_symbol_using read_builtin fn_name context loc
      (tmdict, signatures) name indices args =
    let
      val builtin =
        if #solver context = NONE then
          SmtLib_Logics.neutral_term_spelling tmdict name
        else name
      val _ =
        if builtin = "select" andalso List.null indices andalso
           not (Option.isSome signatures) then
          require_z3_select fn_name context loc
        else ()
      fun arity_mismatch symbol expected actual =
        type_error fn_name context loc NONE NONE
          ("ArraysEx " ^ symbol ^ " arity mismatch: expected " ^
           Int.toString expected ^ " arguments, actual argument count " ^
           Int.toString actual)
      fun grouped_selection () =
        case (builtin, args) of
          ("select", array :: supplied) =>
            (case z3_array_surface (#solver context = SOME "Z3")
                (checked_surface_sort array) of
               MapSort (rank, _, _) =>
                 if #solver context <> SOME "Z3" orelse rank = 1 then NONE
                 else if List.length supplied = rank then
                   SOME (apply_checked_args GroupedSelect fn_name
                     context loc "ArraysEx select" array supplied)
                 else arity_mismatch "select" (rank + 1) (List.length args)
             | _ => NONE)
        | _ => NONE
      fun array_dom_rng symbol array_sort =
        SOME (Type.dom_rng array_sort)
        handle Feedback.HOL_ERR _ =>
          type_error fn_name context loc NONE (SOME array_sort)
            ("ArraysEx " ^ symbol ^ " array sort mismatch: expected " ^
             "Array Index Element")
      fun check_array_builtin arg_sorts =
        if not (List.null indices) then ()
        else
          case (builtin, arg_sorts) of
            ("select", [array_sort, index_sort]) =>
              let val (expected_index, _) =
                    valOf (array_dom_rng "select" array_sort)
              in
                if index_sort = expected_index orelse
                   int_to_real_expected expected_index index_sort then ()
                else
                  type_error fn_name context loc (SOME expected_index)
                    (SOME index_sort)
                    "ArraysEx select index sort mismatch"
              end
          | ("select", _) =>
              arity_mismatch "select" 2 (List.length arg_sorts)
          | ("store", [array_sort, index_sort, value_sort]) =>
              let val (expected_index, expected_value) =
                    valOf (array_dom_rng "store" array_sort)
              in
                if index_sort <> expected_index andalso
                   not (int_to_real_expected expected_index index_sort) then
                  type_error fn_name context loc (SOME expected_index)
                    (SOME index_sort)
                    "ArraysEx store index sort mismatch"
                else if value_sort <> expected_value andalso
                        not (int_to_real_expected expected_value value_sort) then
                  type_error fn_name context loc (SOME expected_value)
                    (SOME value_sort)
                    "ArraysEx store value sort mismatch"
                else ()
              end
          | ("store", _) =>
              arity_mismatch "store" 3 (List.length arg_sorts)
          | _ => ()
      fun sequence_element sequence =
        case checked_surface_sort sequence of
          ConstructorSort (ty, [element]) =>
            if listSyntax.is_list_type ty then SOME element else NONE
        | _ => NONE
      fun sequence_callback_result () =
        let
          val z3 = #solver context = SOME "Z3"
          val equivalent = dialect_sorts_equivalent context
          val index = SOME (RigidSort intSyntax.int_ty)
          fun matches _ NONE = true
            | matches actual (SOME expected) = equivalent actual expected
          fun callback_sort surface =
            case z3_array_surface z3 surface of
              MapSort (rank, domain, range) => SOME (rank, domain, range)
            | ArraySort (domain, range) => SOME (1, domain, range)
            | _ => NONE
          fun check callback domains result =
            let
              fun mismatch () =
                type_error fn_name context loc NONE NONE
                  (builtin ^ " callback sort mismatch")
              fun consume range [] =
                    if matches range result then range else mismatch ()
                | consume sort (expected :: rest) =
                    (case callback_sort sort of
                       SOME (_, domain, range) =>
                         if matches domain expected then consume range rest
                         else mismatch ()
                     | NONE => mismatch ())
              val surface = checked_surface_sort callback
              val _ =
                if not z3 orelse
                   (case callback_sort surface of
                      SOME (rank, _, _) => rank = List.length domains
                    | NONE => false)
                then () else mismatch ()
            in
              consume surface domains
            end
          fun mapped element =
            SOME (fn sort => ConstructorSort (sort, [element]))
          fun folded prefix callback acc sequence =
            let
              val surface = checked_surface_sort acc
              val _ = check callback
                (prefix @ [SOME surface, sequence_element sequence])
                (SOME surface)
            in
              SOME (fn _ => surface)
            end
        in
          case (builtin, args) of
            ("seq.map", [callback, sequence]) =>
              if z3 then
                mapped (check callback [sequence_element sequence] NONE)
              else NONE
          | ("seq.nth", [sequence, _]) =>
              if z3 then Option.map (fn surface => fn _ => surface)
                (sequence_element sequence)
              else NONE
          | ("seq.mapi", [callback, _, sequence]) =>
              mapped (check callback [index, sequence_element sequence] NONE)
          | (operator, [callback, acc, sequence]) =>
              if z3 andalso
                 (operator = "seq.foldl" orelse operator = "seq.fold_left")
              then folded [] callback acc sequence else NONE
          | (operator, [callback, _, acc, sequence]) =>
              if operator = "seq.foldli" orelse operator = "seq.fold_lefti"
              then folded [index] callback acc sequence else NONE
          | _ => NONE
        end
      fun check_surface_builtin () =
        let
          val dialect_sorts_equivalent = dialect_sorts_equivalent context
          val surface_sort_compatible = surface_sort_compatible context
          val array_index_element = array_index_element context
          fun require_set operator surface =
            if is_set_surface surface then ()
            else type_error fn_name context loc NONE NONE
              (operator ^ " requires a Set sort")
          fun require_map operator surface =
            case surface of
              MapSort _ => ()
            | _ => type_error fn_name context loc NONE NONE
                (operator ^ " requires a function sort")
          val surfaces = List.map checked_surface_sort args
          fun require_same_surfaces operator surfaces =
            case surfaces of
              [] => ()
            | surface :: rest =>
                if List.all (dialect_sorts_equivalent surface) rest then ()
                else type_error fn_name context loc NONE NONE
                  (operator ^ " arguments must have the same surface sort")
          fun require_regex_for operator sequence regex =
            case regex of
              ConstructorSort (_, [pattern_sort]) =>
                require_same_surfaces operator [sequence, pattern_sort]
            | _ => ()
          fun require_set_args surfaces =
            (List.app (require_set name) surfaces;
             require_same_surfaces name surfaces)
          fun check_sets () =
            case (builtin, surfaces) of
              ("set.member", [_ , set]) => require_set "set.member" set
            | ("set.insert", _ :: rest) =>
                (case List.rev rest of set :: _ =>
                   require_set "set.insert" set | [] => ())
            | ("set.union", sets) => require_set_args sets
            | ("set.inter", sets) => require_set_args sets
            | ("set.minus", sets) => require_set_args sets
            | ("set.subset", sets) => require_set_args sets
            | ("set.complement", [set]) => require_set "set.complement" set
            | ("set.choose", [set]) => require_set "set.choose" set
            | ("set.card", [set]) => require_set "set.card" set
            | ("set.map", [map, set]) =>
                (require_map "set.map" map; require_set "set.map" set)
            | ("set.filter", [predicate, set]) =>
                (require_map "set.filter" predicate;
                 require_set "set.filter" set)
            | ("set.all", [predicate, set]) =>
                (require_map "set.all" predicate; require_set "set.all" set)
            | ("set.some", [predicate, set]) =>
                (require_map "set.some" predicate;
                 require_set "set.some" set)
            | ("set.is_empty", [set]) => require_set "set.is_empty" set
            | ("set.is_singleton", [set]) =>
                require_set "set.is_singleton" set
            | _ => ()
        in
          if not (List.null indices) then () else
          (check_sets ();
          (case builtin of
             "=" => require_same_surfaces "=" surfaces
           | "distinct" => require_same_surfaces "distinct" surfaces
           | "seq.++" => require_same_surfaces "seq.++" surfaces
           | "seq.contains" => require_same_surfaces "seq.contains" surfaces
           | "seq.indexof" =>
               (case surfaces of first :: second :: _ =>
                  require_same_surfaces "seq.indexof" [first, second]
                | _ => ())
           | "seq.replace" => require_same_surfaces "seq.replace" surfaces
           | "seq.prefixof" => require_same_surfaces "seq.prefixof" surfaces
           | "seq.suffixof" => require_same_surfaces "seq.suffixof" surfaces
           | "seq.update" =>
               (case surfaces of first :: _ :: third :: _ =>
                  require_same_surfaces "seq.update" [first, third]
                | _ => ())
           | "seq.replace_all" => require_same_surfaces builtin surfaces
           | "str.replace_all" => require_same_surfaces builtin surfaces
           | "seq.last_indexof" => require_same_surfaces builtin surfaces
           | _ => ());
          (case (builtin, surfaces) of
             ("seq.in.re", [sequence, regex]) =>
               require_regex_for builtin sequence regex
           | (operator, [sequence, regex, replacement]) =>
               if operator = "str.replace_re" orelse
                  operator = "str.replace_re_all" then
                 (require_same_surfaces operator [sequence, replacement];
                  require_regex_for operator sequence regex)
               else ()
           | _ => ());
          case (builtin, surfaces) of
            ("select", [set_surface, actual_index]) =>
              if is_bag_surface set_surface then
                type_error fn_name context loc NONE NONE
                  "ArraysEx select requires an Array sort, not a Bag"
              else if is_set_surface set_surface andalso
                      #solver context <> SOME "Z3" then
                if #solver context = SOME "cvc5" then
                  type_error fn_name context loc NONE NONE
                    "Z3 Set select is unavailable in the cvc5 dialect"
                else ()
              else
                let
                  fun require_index index =
                    if surface_sort_compatible index actual_index then ()
                    else type_error fn_name context loc NONE NONE
                      "ArraysEx select surface sort mismatch"
                  fun not_an_array () =
                    type_error fn_name context loc NONE NONE
                      "ArraysEx select requires an Array sort"
                in
                  case array_index_element set_surface of
                    SOME (index, _) => require_index index
                  | NONE => not_an_array ()
                end
          | ("store", [set_surface, actual_index, actual_element]) =>
              (case array_index_element set_surface of
                 SOME (index, element) =>
                   if surface_sort_compatible index actual_index andalso
                      surface_sort_compatible element actual_element then ()
                   else type_error fn_name context loc NONE NONE
                     "ArraysEx store surface sort mismatch"
               | NONE =>
                 (* A Set or Bag surface is a ConstructorSort, so it can
                    never be the array surface matched above. *)
                 if is_bag_surface set_surface then
                   type_error fn_name context loc NONE NONE
                     "ArraysEx store requires an Array sort, not a Bag"
                 else if is_set_surface set_surface then
                   if #solver context = SOME "cvc5" then
                     type_error fn_name context loc NONE NONE
                       "Z3 Set store is unavailable in the cvc5 dialect"
                   else ()
                 else type_error fn_name context loc NONE NONE
                   "ArraysEx store requires an Array sort")
          | ("ite", _ :: then_sort :: else_sort :: _) =>
              if dialect_sorts_equivalent then_sort else_sort then ()
              else type_error fn_name context loc NONE NONE
                "ite branch surface sort mismatch"
          | ("set.complement", [set_surface]) =>
              if #solver context = SOME "cvc5" andalso
                 not (finite_cvc5_set_surface set_surface) then
                type_error fn_name context loc NONE NONE
                  "cvc5 set.complement requires a finite element sort"
              else ()
          | _ => ())
        end
      fun collection_result_surface element_surface sort =
        if pred_setSyntax.is_set_type sort orelse
           bagSyntax.is_bag_ty sort then
          ConstructorSort (sort, [element_surface])
        else RigidSort sort
      fun collapsed_collection_result_surface sort =
        if pred_setSyntax.is_set_type sort then
          let val element = pred_setSyntax.dest_set_type sort in
            ConstructorSort (sort, [RigidSort element])
          end
        else if bagSyntax.is_bag_ty sort then
          let val element = bagSyntax.base_type
            (Term.mk_var ("collection_result", sort)) in
            ConstructorSort (sort, [RigidSort element])
          end
        else RigidSort sort
      fun terminal_map_surface surface =
        case surface of
          MapSort (_, _, range) => terminal_map_surface range
        | _ => surface
      fun result_surface_sort sort =
        case (builtin, args) of
          ("set.filter", _ :: set :: _) => checked_surface_sort set
        | ("bag.filter", _ :: bag :: _) => checked_surface_sort bag
        | ("set.map", map :: _) =>
            collection_result_surface (terminal_map_surface
              (checked_surface_sort map)) sort
        | ("bag.map", map :: _) =>
            collection_result_surface (terminal_map_surface
              (checked_surface_sort map)) sort
        | ("seq.map", map :: _) =>
            ConstructorSort (sort, [terminal_map_surface
              (checked_surface_sort map)])
        | ("seq.to.re", [sequence]) =>
            if sort = SmtLib_Theories.reglan_ty then RigidSort sort
            else ConstructorSort (sort, [checked_surface_sort sequence])
        | ("set.singleton", element :: _) =>
            collection_result_surface (checked_surface_sort element) sort
        | ("set.comprehension", _ :: value :: _) =>
            collection_result_surface (terminal_map_surface
              (checked_surface_sort value)) sort
        | ("seq.unit", element :: _) =>
            if Type.compare (sort, smtstr_ty) = EQUAL then
              RigidSort smtstr_ty
            else
              ConstructorSort (sort,
                [checked_surface_sort element])
        | ("select", array :: _) =>
            (case checked_surface_sort array of
               ArraySort (_, element) => element
             | MapSort (_, _, range) => range
             | _ => RigidSort sort)
        | ("store", array :: _) => checked_surface_sort array
        | ("ite", _ :: then_term :: else_term :: _) =>
            let
              val then_surface = checked_surface_sort then_term
              val else_surface = checked_surface_sort else_term
            in
              if surface_sort_compatible context then_surface else_surface then
                else_surface
              else then_surface
            end
        | (_, [arg]) =>
            (case surface_component_of_type sort
                (checked_surface_sort arg) of
               SOME surface_sort => surface_sort
             | NONE => RigidSort sort)
        | _ =>
            (case Lib.get_first
                (fn arg =>
                  let val surface_sort = checked_surface_sort arg in
                    if same_sort sort
                         (surface_sort_type surface_sort) then
                      SOME surface_sort
                    else NONE
                  end) args of
               SOME surface_sort => surface_sort
             | NONE => collapsed_collection_result_surface sort)
    in
      if List.null indices andalso name = "@bbterm" then
        let
          val arg_terms = List.map checked_term args
          val arg_sorts = List.map checked_sort args
          val t =
            read_builtin tmdict name [] arg_terms
            handle SmtLib_Theories.ParseDecline
                (Feedback.HOL_ERR holerr) =>
              type_error fn_name context loc NONE NONE
                ("could not resolve symbol '" ^ name ^ "' for actual sorts " ^
                 sort_list_to_string arg_sorts ^ ": " ^
                 Feedback.message_of holerr)
        in
          checked_term_of t
        end
      else if List.null indices then
        (case signatures of
           SOME signatures =>
             apply_user_signature fn_name context loc name args signatures
         | NONE =>
             case grouped_selection () of
               SOME result => result
             | NONE =>
             let
               val arg_terms = List.map checked_term args
               val arg_sorts = List.map checked_sort args
               val _ = check_array_builtin arg_sorts
               val _ = check_surface_builtin ()
               val sequence_result = sequence_callback_result ()
               (* Z3 also lexes a leading minus as part of a numeric atom.
                  Use the logic's ordinary numeral and unary-minus overloads
                  so signed literals have the same sort as their magnitudes. *)
               fun parse_builtin () =
                 if #solver context <> SOME "cvc5" andalso
                    List.null arg_terms andalso String.size name > 1 andalso
                    String.sub (name, 0) = #"-" andalso
                    Char.isDigit (String.sub (name, 1)) then
                   let val magnitude = String.extract (name, 1, NONE) in
                     (read_builtin tmdict "-" []
                        [read_builtin tmdict magnitude [] []]
                      handle SmtLib_Theories.ParseDecline _ =>
                        read_builtin tmdict name [] [])
                   end
                 else read_builtin tmdict name [] arg_terms
               val t =
                 (case (builtin, args) of
                    ("select", [array, index]) =>
                      select_term context (checked_surface_sort array)
                        (checked_term array, checked_term index)
                        (fn _ => read_builtin tmdict name [] arg_terms)
                  | ("store", [set_tm, element, value]) =>
                      if is_set_surface (checked_surface_sort set_tm) andalso
                         #solver context <> SOME "cvc5" andalso
                         Term.aconv (checked_term value) boolSyntax.T then
                        pred_setSyntax.mk_insert
                          (checked_term element, checked_term set_tm)
                      else if is_set_surface (checked_surface_sort set_tm) andalso
                              #solver context <> SOME "cvc5" andalso
                              Term.aconv (checked_term value) boolSyntax.F then
                        pred_setSyntax.mk_delete
                          (checked_term set_tm, checked_term element)
                      else
                        read_builtin tmdict name [] arg_terms
                  | _ => parse_builtin ())
                 handle SmtLib_Theories.ParseDecline
                     (Feedback.HOL_ERR holerr) =>
                   type_error fn_name context loc NONE NONE
                     ("could not resolve symbol '" ^ name ^
                      "' for actual sorts " ^ sort_list_to_string arg_sorts ^
                      ": " ^ Feedback.message_of holerr)
             in
               let
                 val result_sort = Term.type_of t
                 val result_surface =
                   case sequence_result of
                     SOME surface => surface result_sort
                   | NONE => result_surface_sort result_sort
                 fun finite_binder surface =
                   case surface of
                     MapSort (_, domain, range) =>
                       finite_cvc5_binder_surface domain andalso
                       (case range of
                          MapSort _ => finite_binder range
                        | _ => true)
                   | _ => false
               in
                 if builtin = "set.comprehension" andalso
                    #solver context = SOME "cvc5" andalso
                    not (List.all (finite_binder o checked_surface_sort) args)
                 then type_error fn_name context loc NONE NONE
                   "cvc5 set.comprehension requires finite binder sorts"
                 else CheckedTerm {term = t, sort = result_sort,
                   surface_sort = result_surface}
               end
             end)
      else
        let
          val arg_terms = List.map checked_term args
          val arg_sorts = List.map checked_sort args
          val t =
            read_builtin tmdict name indices arg_terms
            handle SmtLib_Theories.ParseDecline
                (Feedback.HOL_ERR holerr) =>
              type_error fn_name context loc NONE NONE
                ("could not resolve indexed symbol '" ^ name ^
                 "' for actual sorts " ^ sort_list_to_string arg_sorts ^
                 ": " ^ Feedback.message_of holerr)
        in
          checked_term_of t
        end
    end

  and constructor_arg_types ty =
    case Lib.total Type.dom_rng ty of
      NONE => []
    | SOME (domain, range) => domain :: constructor_arg_types range

  and const_name tm =
    if Term.is_var tm then Lib.fst (Term.dest_var tm)
    else (#Name (Term.dest_thy_const tm)
          handle Feedback.HOL_ERR _ => Lib.fst (Term.dest_const tm))

  and placeholder_match_constructors sigdict scrutinee_sort =
    let
      (* Placeholder datatypes carry a rigid family tag in the leftmost
         component of their type. Only the parameters may be instantiated. *)
      fun family ty =
        case Lib.total pairSyntax.dest_prod ty of
          SOME (left, _) => family left
        | NONE => ty
      val scrutinee_family = family scrutinee_sort
      fun constructor ({tm, range, origin, ...}:
          function_signature) =
        if origin = PlaceholderConstructor andalso
           family range = scrutinee_family
        then Option.map (fn subst => Term.inst subst tm)
          (Lib.total (Type.match_type range) scrutinee_sort)
        else NONE
    in
      List.mapPartial constructor
        (List.concat (List.map #2 (Redblackmap.listItems sigdict)))
    end

  and constructors_for_match context loc scrutinee_sort =
    let
      val constructors =
        List.map (TypeBasePure.cinst scrutinee_sort)
          (TypeBase.constructors_of scrutinee_sort)
        handle Feedback.HOL_ERR _ =>
          type_error "typecheck_match" context loc NONE
            (SOME scrutinee_sort)
            "match scrutinee sort is not an elaborated datatype"
    in
      if List.null constructors then
        type_error "typecheck_match" context loc NONE (SOME scrutinee_sort)
          "match scrutinee sort has no datatype constructors"
      else constructors
    end

  and constructor_pattern_with_names ctor names =
    let
      val arg_tys = constructor_arg_types (Term.type_of ctor)
      val _ =
        if List.length names = List.length arg_tys then ()
        else raise ERR "constructor_pattern_with_names"
          "binder count does not match constructor arity"
      val vars = ListPair.map Term.mk_var (names, arg_tys)
    in
      (Term.list_mk_comb (ctor, vars), vars)
    end

  and generated_constructor_pattern ctor =
    let
      val arg_tys = constructor_arg_types (Term.type_of ctor)
      val names = List.tabulate (List.length arg_tys,
        fn i => "match" ^ Int.toString i)
    in
      constructor_pattern_with_names ctor names
    end

  and constructor_for_pattern context loc sigdict scrutinee_sort constructors
      smt_name =
    let
      fun instantiate
          ({tm, domain, domain_surface, range, origin, ...}:
            function_signature) =
        let
          val subst = Type.match_type range scrutinee_sort
          val tm = Term.inst subst tm
          val domain = List.map (Type.type_subst subst) domain
          val domain_surface =
            List.map (instantiate_surface_sort subst) domain_surface
          val hol_name = const_name tm
        in
          case Redblackmap.peek (constructors, hol_name) of
            SOME ctor => if Term.is_var ctor andalso
                            origin <> PlaceholderConstructor then NONE else
              SOME {smt_name = smt_name, hol_name = hol_name,
                constructor = ctor, domain = domain,
                domain_surface = domain_surface}
          | NONE => NONE
        end
        handle Feedback.HOL_ERR _ => NONE
    in
      case peek_signatures (sigdict, smt_name) of
        SOME signatures =>
          (case Lib.get_first instantiate signatures of
             SOME result => result
           | NONE =>
               type_error "typecheck_match" context loc NONE
                 (SOME scrutinee_sort)
                 ("unknown match constructor '" ^ smt_name ^
                  "' for scrutinee sort " ^ type_to_string scrutinee_sort))
      | NONE =>
          type_error "typecheck_match" context loc NONE (SOME scrutinee_sort)
            ("unknown match constructor '" ^ smt_name ^
             "' for scrutinee sort " ^ type_to_string scrutinee_sort)
    end

  (* Pattern binders keep the surface sort the pattern gives them: a binder
     for a '(Pair Int)' field must be usable wherever a '(Pair Int)' term is,
     which a plain rigid sort would not be. *)
  and add_pattern_bindings bindings (tmdict, sigdict) =
    List.foldl
      (fn ((var, surface_sort), (tmdict, sigdict)) =>
        let val name = Lib.fst (Term.dest_var var)
        in
          add_local_signature ((name, var, surface_sort), (tmdict, sigdict))
        end)
      (tmdict, sigdict) bindings

  and reject_duplicate_pattern_binders context loc names =
    let
      (* Report the leftmost binder whose name appears again. *)
      fun check (name, (seen, duplicate)) =
        if Redblackset.member (seen, name) then (seen, SOME name)
        else (Redblackset.add (seen, name), duplicate)
      val (_, duplicate) =
        List.foldl check (Redblackset.empty String.compare, NONE)
          (List.rev names)
    in
      case duplicate of
        NONE => ()
      | SOME name =>
          type_error "typecheck_match" context loc NONE NONE
            ("duplicate match pattern binder '" ^ name ^ "'")
    end

  and typecheck_match elaborate_datatypes context
      (env as (tydict, tmdict, sigdict)) loc scrutinee branches =
    let
      val _ =
        if List.null branches then
          type_error "typecheck_match" context loc NONE NONE
            "match expression must have at least one branch"
        else ()
      val scrutinee_checked =
        typecheck_term_with_options elaborate_datatypes context env scrutinee
      val scrutinee_term = checked_term scrutinee_checked
      val scrutinee_sort = checked_sort scrutinee_checked
      val constructors =
        if elaborate_datatypes then
          constructors_for_match context (loc_of scrutinee) scrutinee_sort
        else
          case placeholder_match_constructors sigdict scrutinee_sort of
            [] => type_error "typecheck_match" context (loc_of scrutinee)
                    NONE (SOME scrutinee_sort)
                    "match scrutinee sort has no datatype constructors"
          | constructors => constructors
      val constructors = List.map (fn ctor => (const_name ctor, ctor))
        constructors
      val constructors_by_name =
        List.foldr (fn ((name, ctor), by_name) =>
          Redblackmap.insert (by_name, name, ctor))
          (Redblackmap.mkDict String.compare) constructors

      fun check_body local_tmdict local_sigdict body =
        typecheck_term_with_options elaborate_datatypes context
          (tydict, local_tmdict, local_sigdict) body

      fun check_constructor_branch branch_loc pattern_loc ctor_name binder_names
          body =
        let
          val ctor_s = located_string_node ctor_name
          val binders = List.map located_string_node binder_names
          val _ = reject_duplicate_pattern_binders context pattern_loc binders
          val {hol_name, constructor, domain, domain_surface, ...} =
            constructor_for_pattern context (loc_of ctor_name) sigdict
              scrutinee_sort constructors_by_name ctor_s
          val _ =
            if List.length binders = List.length domain then ()
            else
              type_error "typecheck_match" context pattern_loc NONE NONE
                ("constructor pattern '" ^ ctor_s ^ "' arity mismatch: " ^
                 "expected " ^ Int.toString (List.length domain) ^
                 " binders, actual " ^ Int.toString (List.length binders))
          val vars = ListPair.map Term.mk_var (binders, domain)
          val (local_tmdict, local_sigdict) =
            add_pattern_bindings (ListPair.zip (vars, domain_surface))
              (tmdict, sigdict)
          val body_checked = check_body local_tmdict local_sigdict body
          val pattern = Term.list_mk_comb (constructor, vars)
        in
          CheckedMatchConstructor {
            smt_name = ctor_s,
            hol_name = hol_name,
            constructor = constructor,
            pattern = pattern,
            body = body_checked,
            loc = branch_loc
          }
        end

      fun check_default_branch branch_loc name body =
        let
          val var = Term.mk_var (located_string_node name, scrutinee_sort)
          val (local_tmdict, local_sigdict) =
            add_pattern_bindings
              [(var, checked_surface_sort scrutinee_checked)]
              (tmdict, sigdict)
          val body_checked = check_body local_tmdict local_sigdict body
        in
          CheckedMatchDefault {var = var, body = body_checked, loc = branch_loc}
        end

      fun check_branch branch =
        case node_of branch of
          MatchCase (pattern, body) =>
            (case node_of pattern of
               MatchPatternConstructor (ctor_name, binders) =>
                 check_constructor_branch (loc_of branch) (loc_of pattern)
                   ctor_name binders body
             | MatchPatternAtom name =>
                 (case Lib.total
                    (constructor_for_pattern context (loc_of name) sigdict
                      scrutinee_sort constructors_by_name)
                    (located_string_node name) of
                    SOME {constructor, domain = [], hol_name, ...} =>
                      let
                        val body_checked = check_body tmdict sigdict body
                      in
                        CheckedMatchConstructor {
                          smt_name = located_string_node name,
                          hol_name = hol_name,
                          constructor = constructor,
                          pattern = constructor,
                          body = body_checked,
                          loc = loc_of branch
                        }
                      end
                  | SOME {domain, ...} =>
                      type_error "typecheck_match" context (loc_of pattern)
                        NONE NONE
                        ("constructor pattern '" ^ located_string_node name ^
                         "' arity mismatch: expected " ^
                         Int.toString (List.length domain) ^
                         " binders, actual 0")
                  | NONE => check_default_branch (loc_of branch) name body))

      val checked_branches = List.map check_branch branches

      fun body_sort branch =
        case branch of
          CheckedMatchConstructor {body, ...} => checked_sort body
        | CheckedMatchDefault {body, ...} => checked_sort body
      fun body_loc branch =
        case branch of
          CheckedMatchConstructor {loc, ...} => loc
        | CheckedMatchDefault {loc, ...} => loc
      val result_sort = body_sort (hd checked_branches)
      val result_surface_sort =
        (case hd checked_branches of
           CheckedMatchConstructor {body, ...} => checked_surface_sort body
         | CheckedMatchDefault {body, ...} => checked_surface_sort body)
      fun branch_surface_sort branch =
        case branch of
          CheckedMatchConstructor {body, ...} => checked_surface_sort body
        | CheckedMatchDefault {body, ...} => checked_surface_sort body
      val _ =
        List.app
          (fn branch =>
            if body_sort branch = result_sort andalso
               dialect_sorts_equivalent context (branch_surface_sort branch)
                 result_surface_sort then ()
            else type_error "typecheck_match" context (body_loc branch)
              (SOME result_sort) (SOME (body_sort branch))
              "match branch result sort mismatch")
          checked_branches

      fun scan [] seen default = (seen, default)
        | scan (branch :: rest) seen default =
            (case branch of
               CheckedMatchConstructor {smt_name, hol_name, loc, ...} =>
                 let
                   fun duplicate _ =
                     type_error "typecheck_match" context loc NONE NONE
                       ("duplicate match constructor pattern '" ^
                        smt_name ^ "'")
                 in scan rest
                   (Redblackmap.insertWith duplicate
                     (seen, hol_name, (branch, Option.isSome default))) default
                 end
             | CheckedMatchDefault {loc, ...} =>
                 (case default of
                    NONE => scan rest seen (SOME branch)
                  | SOME _ =>
                      type_error "typecheck_match" context loc NONE NONE
                        "duplicate match default pattern"))
      val (covered, default) =
        scan checked_branches (Redblackmap.mkDict String.compare) NONE
      val _ =
        if Option.isSome default orelse
           Redblackmap.numItems covered =
             Redblackmap.numItems constructors_by_name then ()
        else case List.find (fn (name, _) =>
               not (Redblackmap.inDomain (covered, name))) constructors of
            NONE => ()
          | SOME (name, _) =>
              type_error "typecheck_match" context loc NONE NONE
                ("non-exhaustive match: missing constructor pattern '" ^
                 name ^ "'")

      fun branch_for_constructor (name, ctor) =
        let
          (* A default preceding the constructor pattern takes priority. *)
          val branch = case Redblackmap.peek (covered, name) of
              SOME (explicit, false) => SOME explicit
            | _ => default
        in
          case branch of
            SOME (CheckedMatchConstructor {pattern, body, ...}) =>
              (pattern, checked_term body)
          | SOME (CheckedMatchDefault {var, body, ...}) =>
              let
                val pattern =
                  if elaborate_datatypes then
                    #1 (generated_constructor_pattern ctor)
                  else Term.list_mk_comb (ctor, List.map Term.genvar
                    (constructor_arg_types (Term.type_of ctor)))
                val rhs = Term.subst
                  [{redex = var, residue = pattern}]
                  (checked_term body)
              in
                (pattern, rhs)
              end
          | NONE =>
              raise ERR "typecheck_match"
                "missing constructor without a matching branch"
        end
      val cases = List.map branch_for_constructor constructors
      val case_term =
        if elaborate_datatypes then TypeBase.mk_case (scrutinee_term, cases)
        else
          (* A typechecking placeholder has no datatype eliminator. Keep the
             typed scrutinee and abstract the binders in every branch. *)
          let
            fun branch_function (pattern, body) =
              Term.list_mk_abs (#2 (boolSyntax.strip_comb pattern), body)
            val args = scrutinee_term :: List.map branch_function cases
            val case_fn = boolSyntax.mk_arb (boolSyntax.list_mk_fun
              (List.map Term.type_of args, result_sort))
          in Term.list_mk_comb (case_fn, args) end
        handle Feedback.HOL_ERR holerr =>
          type_error "typecheck_match" context loc NONE NONE
            ("could not construct datatype match case: " ^
             Feedback.message_of holerr)
    in
      CheckedTerm {
        term = case_term,
        sort = result_sort,
        surface_sort = result_surface_sort
      }
    end

  and typecheck_term_with_options elaborate_datatypes context env term_ast =
    let
      val (tydict, tmdict, sigdict) = env
      val z3 = #solver context = SOME "Z3"
      fun check t = typecheck_term_with_options elaborate_datatypes context env t
      fun apply_operator loc syntax_loc operator head args =
        if not (apply_operator_available context operator) then
          type_error "typecheck_term" context loc NONE NONE
            ("apply operator '" ^ operator ^
             "' is unavailable in the selected theory")
        else if List.null args then
          type_error "typecheck_term" context loc NONE
            (SOME (checked_sort head))
            ("apply operator '" ^ operator ^
             "' expects a map term and at least one argument")
        else
          let
            val detail = "apply operator '" ^ operator ^ "'"
            val checked = apply_checked_args MapApplication
              "typecheck_term" context loc detail head args
            val dictionary_term = t_with_term_args tmdict operator []
              (checked_term head :: List.map checked_term args)
              handle Feedback.HOL_ERR holerr =>
                type_error "typecheck_term" context loc NONE NONE
                  (detail ^ " dictionary resolution failed: " ^
                   Feedback.message_of holerr)
            val _ =
              if Term.aconv dictionary_term (checked_term checked) then ()
              else
                type_error "typecheck_term" context loc NONE NONE
                  (detail ^ " dictionary resolution disagreed with " ^
                   "curried application")
            val _ = note_surface_event context ApplyOperatorUsed
            val _ = if operator = "_" then
                #record_underscore_apply context syntax_loc
              else ()
          in
            checked_term_with_surface_sort
              (checked_surface_sort checked) dictionary_term
          end

      fun array_map loc indices args =
        let
          fun reject loc message =
            type_error "typecheck_term" context loc NONE NONE
              ("ArraysEx map " ^ message)
          fun bad_rank term =
            reject (loc_of term)
              "expects a function name or a rank (f (S ...) R)"
          fun name_of term =
            case node_of term of
              TermIdentifier name => located (loc_of term) name
            | _ => bad_rank term
          fun sort_of term =
            located (loc_of term)
              (case node_of term of
                 TermIdentifier name => SortIdentifier name
               | TermIndexed (head, indices) =>
                   SortIndexed (head, List.map name_of indices)
               | TermApply (head, args as _ :: _) =>
                   SortApply (name_of head, List.map sort_of args)
               | _ => bad_rank term)
          fun check_sort term =
            #2 (typecheck_sort_and_surface context tydict (sort_of term))
          fun function_head term =
            case node_of term of
              TermIdentifier name => (name, [])
            | TermIndexed (name, indices) =>
                (located_string_node name, List.map
                  (fn idx => index_term_from_ast (fn () => check idx) idx)
                  indices)
            | _ => bad_rank term
          val ((name, function_indices), rank) =
            case indices of
              [index] =>
                (case node_of index of
                   TermIdentifier _ => (function_head index, NONE)
                 | TermApply (f, [domain, range]) =>
                     (case node_of domain of
                        TermApply (first, rest) =>
                          (function_head f,
                           SOME (List.map check_sort (first :: rest),
                                 check_sort range))
                      | _ => bad_rank index)
                 | _ => bad_rank index)
            | _ => reject loc "expects one function index"
          fun array_arg term =
            let val value = check term
            in
              case array_index_element context (checked_surface_sort value) of
                SOME (index, element) => (index, element, value)
              | NONE => reject (loc_of term) "expects Array operands"
            end
          val arrays = List.map array_arg args
          val (index, _, _) =
            case arrays of
              first :: _ => first
            | [] => reject loc "expects at least one Array operand"
          fun exact (left, right) =
            same_sort (surface_sort_type left) (surface_sort_type right)
            andalso dialect_sorts_equivalent context left right
          val () =
            if List.all (fn (other, _, _) => exact (index, other)) arrays
            then ()
            else reject loc "operand index sorts differ"
          val elements = List.map (fn (_, element, _) => element) arrays
          val () =
            case rank of
              SOME (domain, _) =>
                if ListPair.allEq exact (domain, elements) then ()
                else reject loc
                  "function rank does not match Array element sorts"
            | NONE => ()
          val signatures =
            if List.null function_indices then peek_signatures (sigdict, name)
            else NONE
          val functions =
            case signatures of
              SOME entries => List.map #tm entries
            | NONE => []
          val operands = List.map (checked_term o #3) arrays
          val x = Term.variant (Term.free_varsl (functions @ operands))
            (Term.mk_var ("array_map_x", surface_sort_type index))
          val selections =
            List.map (fn (_, _, array) =>
              select_term context (checked_surface_sort array)
                (checked_term array, x) Term.mk_comb) arrays
          val selected_sorts = List.map surface_sort_type elements
          fun result_matches actual =
            case rank of
              SOME (_, range) => exact (range, actual)
            | NONE => true
          val (body, range) =
            case signatures of
              SOME signatures =>
                let
                  fun resolve signature_ =
                    case instantiate_signature context selected_sorts elements
                        signature_ of
                      SOME {tm, domain_surface, range_surface, ...} =>
                        if ListPair.allEq exact (domain_surface, elements)
                           andalso result_matches range_surface then
                          SOME
                            (Term.list_mk_comb (tm, selections), range_surface)
                        else NONE
                    | NONE => NONE
                in
                  case Lib.get_first resolve signatures of
                    SOME result => result
                  | NONE => reject loc
                      ("no matching rank for function '" ^ name ^ "'")
                end
            | NONE =>
                let
                  val entries =
                    Option.getOpt (Redblackmap.peek
                      (#metadata_index context, name), [])
                  val fixed_boolean_rank =
                    List.exists (fn {theory, attributes, ...} =>
                      theory = "Core" andalso not (#overloaded attributes))
                      entries
                  val () =
                    if Option.isSome rank orelse fixed_boolean_rank then ()
                    else reject loc ("built-in '" ^ name ^
                      "' requires an explicit function rank")
                  val binary =
                    List.exists (fn {attributes, ...} =>
                      #left_associative attributes orelse
                      #right_associative attributes orelse
                      #chainable attributes orelse #pairwise attributes)
                      entries
                  val arity = List.length selections
                  val () =
                    if binary andalso arity > 2 then
                      reject loc "function rank takes at most two operands"
                    else ()
                  val operands = ListPair.mapEq
                    (fn (surface, tm) =>
                      checked_term_with_surface_sort surface tm)
                    (elements, selections)
                  val result = apply_symbol_using t_with_args_raw
                    "typecheck_term" context loc (tmdict, NONE)
                    name function_indices operands
                  val range = checked_surface_sort result
                  val () =
                    if result_matches range then ()
                    else reject loc "function result sort does not match rank"
                in (checked_term result, range) end
        in
          checked_term_with_surface_sort (ArraySort (index, range))
            (Term.mk_abs (x, body))
        end

      fun indexed_or_apply loc syntax_loc name indices outer_args =
        let
          val symbol = located_string_node name
          fun indexed check_indices check_args =
            if List.null indices then
              raise ERR "typecheck_term"
                "indexed identifier requires at least one index"
            else
              let
                val indices = check_indices ()
                val arguments = check_args ()
              in
                apply_symbol "typecheck_term" context loc env
                  symbol indices arguments
              end
        in
          if symbol = "map" andalso #solver context <> SOME "cvc5" andalso
             Redblackmap.inDomain (tydict, "Array") andalso
             (#solver context = SOME "Z3" orelse
              not (Option.isSome (peek_signatures (sigdict, symbol)))) then
            array_map loc indices outer_args
          else if symbol = "is" orelse indexed_term_family context symbol then
            indexed (fn () => List.map (fn term =>
              index_term_from_ast (fn () => check term) term) indices)
              (fn () => List.map check outer_args)
          else
            let
              (* The two interpretations share ordinary operand elaboration.
                 Index numerals still use the index-specific representation. *)
              fun defer term =
                let
                  val result = Susp.delay (fn () =>
                    Exn.Res (check term)
                    handle error as Feedback.HOL_ERR _ => Exn.Exn error)
                in fn () => Exn.release (Susp.force result) end
              val checked_indices = List.map defer indices
              val checked_args = List.map defer outer_args
              fun force_args () = List.map (fn force => force ()) checked_args
              fun force_indices () =
                ListPair.mapEq (fn (term, force) =>
                  index_term_from_ast force term) (indices, checked_indices)
            in
              indexed force_indices force_args
              handle original as Feedback.HOL_ERR _ =>
                if z3 then raise original
                else
                (case Lib.total
                    (fn () =>
                      apply_symbol "typecheck_term" context (loc_of name) env
                        symbol [] []) () of
                   SOME head =>
                     if (case checked_surface_sort head of MapSort _ => true
                         | _ => false) then
                       let
                         val explicit = apply_operator loc syntax_loc "_" head
                           (List.map (fn force => force ()) checked_indices)
                       in
                         apply_checked_args MapApplication
                           "typecheck_term" context loc
                           "higher-order application" explicit (force_args ())
                       end
                     else raise original
                 | NONE => raise original)
            end
        end

      fun z3_or_neutral () =
        case #solver context of SOME "cvc5" => false | _ => true
      fun cvc5_or_neutral () =
        case #solver context of SOME "Z3" => false | _ => true
      fun shadowed name = Option.isSome (peek_signatures (sigdict, name))
      fun as_const_array_or_set sort payload =
        let
          val (expected, expected_surface) =
            typecheck_sort_and_surface context tydict sort
          val payload = check payload
          val _ =
            case expected_surface of
              ArraySort _ => ()
            | surface =>
                if is_set_surface surface then ()
                else type_error "typecheck_term" context (loc_of term_ast)
                  NONE (SOME expected)
                  "const result must have an Array or Set sort"
          val (domain, range) = Type.dom_rng expected
            handle Feedback.HOL_ERR _ =>
              type_error "typecheck_term" context (loc_of term_ast)
                NONE (SOME expected) "Z3 const result must have Array or Set sort"
          val surface_matches =
            case expected_surface of
              ArraySort (_, element) =>
                #solver context <> SOME "Z3" orelse
                surface_sort_compatible context element
                  (checked_surface_sort payload)
            | _ => true
          val _ =
            if checked_sort payload = range andalso surface_matches then ()
            else type_error "typecheck_term" context (loc_of term_ast)
              (SOME range) (SOME (checked_sort payload))
              "constant array payload has the wrong range sort"
          val result =
            if is_set_surface expected_surface andalso
               Term.aconv (checked_term payload) boolSyntax.F then
              pred_setSyntax.mk_empty domain
            else if is_set_surface expected_surface andalso
                    Term.aconv (checked_term payload) boolSyntax.T then
              pred_setSyntax.mk_univ domain
            else
              let
                val x = Term.variant (Term.all_varsl [checked_term payload])
                  (Term.mk_var ("array_const_x", domain))
              in
                Term.mk_abs (x, checked_term payload)
              end
        in
          checked_term_with_surface_sort expected_surface result
        end
      fun as_cvc5_set_constant name sort =
        let
          val (expected, expected_surface) =
            typecheck_sort_and_surface context tydict sort
          val _ = reject_nested_cvc5_collection context (loc_of term_ast)
            expected_surface
          val _ =
            if is_set_surface expected_surface then ()
            else type_error "typecheck_term" context (loc_of term_ast)
              NONE (SOME expected)
              (name ^ " result must have Set sort")
          val element = pred_setSyntax.dest_set_type expected
          val _ =
            if name = "set.universe" andalso #solver context = SOME "cvc5" andalso
               not (finite_cvc5_set_element_type element) then
              type_error "typecheck_term" context (loc_of term_ast) NONE
                (SOME expected)
                "cvc5 set.universe requires a finite element sort"
            else ()
          val set_tm =
            if name = "set.empty" then pred_setSyntax.mk_empty element
            else pred_setSyntax.mk_univ element
        in
          checked_term_with_surface_sort expected_surface set_tm
        end
      fun as_seq_empty sort =
        let
          val (expected, expected_surface) =
            typecheck_sort_and_surface context tydict sort
          val smtstr_ty =
            Type.mk_thy_type {Thy = "smtstring", Tyop = "smtstr", Args = []}
          val empty =
            if listSyntax.is_list_type expected then
              listSyntax.mk_nil (listSyntax.dest_list_type expected)
            else if Type.compare (expected, smtstr_ty) = EQUAL andalso
                    z3_or_neutral () then
              SmtLib_String_Literal.mk_string_term ""
            else
              type_error "typecheck_term" context (loc_of term_ast)
                NONE (SOME expected) "seq.empty result must have Seq sort"
        in
          checked_term_with_surface_sort expected_surface empty
        end
      fun as_cvc5_bag_empty sort =
        let
          val (expected, expected_surface) =
            typecheck_sort_and_surface context tydict sort
          val _ = reject_nested_cvc5_collection context (loc_of term_ast)
            expected_surface
          val _ =
            if bagSyntax.is_bag_ty expected then ()
            else type_error "typecheck_term" context (loc_of term_ast)
              NONE (SOME expected) "bag.empty result must have Bag sort"
          val (element, _) = Type.dom_rng expected
          val bag_tm = Term.inst [{redex = Type.alpha, residue = element}]
            bagSyntax.EMPTY_BAG_tm
        in
          checked_term_with_surface_sort expected_surface bag_tm
        end
      fun apply_z3_name loc name qualifier args =
        let
          val expected =
            Option.map (typecheck_sort_and_surface context tydict) qualifier
          val checked_args = List.map check args
          val signatures = peek_signatures (sigdict, name)
          val local_head =
            case signatures of
              SOME ({origin = LocalBinding, tm, range, range_surface, ...}
                  :: _) =>
                SOME (CheckedTerm {term = tm, sort = range,
                  surface_sort = range_surface})
            | _ => NONE
          val result =
            case local_head of
              SOME head =>
                apply_checked_args LocalApplication "typecheck_term"
                  context loc ("application of '" ^ name ^ "'")
                  head checked_args
            | NONE =>
                apply_symbol_using t_with_term_args_raw
                  "typecheck_term" context loc (tmdict, signatures)
                  name [] checked_args
        in
          case expected of
            NONE => result
          | SOME (sort, surface) =>
              let
                fun matches term =
                  sort = checked_sort term andalso
                  surface_sort_compatible context surface
                    (checked_surface_sort term)
              in
                if matches result orelse
                   Option.getOpt (Option.map matches local_head, false) then
                  result
                else
                  type_error "typecheck_term" context loc (SOME sort)
                    (SOME (checked_sort result))
                    "qualified identifier sort ascription mismatch"
              end
        end
      fun apply_head loc head args =
        case node_of head of
          TermIdentifier name =>
            if z3 then apply_z3_name loc name NONE args
            else apply_symbol "typecheck_term" context loc env name []
              (List.map check args)
        | TermIndexed (name, indices) =>
            indexed_or_apply loc (loc_of head) name indices args
        | head_node =>
            if z3 then
              (case head_node of
                 TermAscribed (Located {node = TermIdentifier name, ...}, sort) =>
                   apply_z3_name loc name (SOME sort) args
               | _ =>
                   type_error "typecheck_term" context loc NONE NONE
                     "Z3 application head must be a named symbol or use select")
            else
              let
                val head_checked = check head
                val checked_args = List.map check args
                val result =
                  case checked_surface_sort head_checked of
                    MapSort _ =>
                      apply_checked_args MapApplication "typecheck_term"
                        context loc "higher-order application"
                        head_checked checked_args
                  | _ =>
                      checked_term_of (Term.list_mk_comb
                        (checked_term head_checked,
                         List.map checked_term checked_args)
                        handle Feedback.HOL_ERR holerr =>
                          type_error "typecheck_term" context loc NONE
                            (SOME (checked_sort head_checked))
                            ("invalid higher-order application: " ^
                             Feedback.message_of holerr))
                val _ = note_surface_event context PartialApplicationUsed
              in
                result
              end
    in
      case node_of term_ast of
        TermIdentifier "seq.empty" =>
          if shadowed "seq.empty" then
            apply_symbol "typecheck_term" context (loc_of term_ast) env
              "seq.empty" [] []
          else
            type_error "typecheck_term" context (loc_of term_ast) NONE NONE
              "seq.empty requires an explicit Seq sort ascription"
      | TermIdentifier name =>
          apply_symbol "typecheck_term" context (loc_of term_ast) env name [] []
      | TermString value =>
          (checked_term_of (SmtLib_String_Literal.mk_string_term value)
           handle SmtLib_String_Literal.InvalidStringLiteral detail =>
             type_error "typecheck_term" context (loc_of term_ast)
               NONE NONE detail)
      | TermIndexed (name, indices) =>
          indexed_or_apply (loc_of term_ast) (loc_of term_ast) name indices []
      | TermApply
          (head as Located {node = TermAscribed
             (Located {node = TermIdentifier "const", ...}, sort), ...}, [payload]) =>
          if shadowed "const" then
            if z3 then apply_head (loc_of term_ast) head [payload]
            else let
              val expected = typecheck_sort context tydict sort
              val (_, range) = Type.dom_rng expected
                handle Feedback.HOL_ERR _ =>
                  type_error "typecheck_term" context (loc_of term_ast)
                    NONE (SOME expected)
                    "qualified function symbol must have a function sort"
              val (_, _, sigdict) = env
              val signatures =
                case peek_signatures (sigdict, "const") of
                  SOME entries => entries
                | NONE => []
              val _ =
                if List.exists (fn {domain, range, ...} =>
                    expected = boolSyntax.list_mk_fun (domain, range))
                  signatures then ()
                else type_error "typecheck_term" context (loc_of term_ast)
                  (SOME expected) NONE
                  "qualified identifier sort ascription mismatch"
              val result = apply_symbol "typecheck_term" context
                (loc_of term_ast) env "const" [] [check payload]
              val _ =
                if checked_sort result = range then ()
                else type_error "typecheck_term" context (loc_of term_ast)
                  (SOME range) (SOME (checked_sort result))
                  "qualified identifier sort ascription mismatch"
            in
              result
            end
          else if z3_or_neutral () orelse
                  not (is_set_surface
                    (surface_sort_of_ast context tydict sort)) then
            as_const_array_or_set sort payload
          else type_error "typecheck_term" context (loc_of term_ast) NONE NONE
            "Z3 const Set syntax is unavailable in the cvc5 dialect"
      | TermApply (_, []) =>
          type_error "typecheck_term" context (loc_of term_ast) NONE NONE
            "function application requires at least one argument"
      | TermApply (head, args) =>
          apply_head (loc_of term_ast) head args
      | TermApplyOperator (operator, head, args) =>
          apply_operator (loc_of term_ast) (loc_of term_ast)
            (located_string_node operator)
            (check head) (List.map check args)
      | TermAscribed
          (ascribed as Located {node = TermIdentifier name, ...}, sort) =>
          if not (shadowed name) andalso
             (name = "set.empty" orelse name = "set.universe") andalso
             cvc5_or_neutral () then
            as_cvc5_set_constant name sort
          else if name = "seq.empty" andalso not (shadowed name) then
            as_seq_empty sort
          else if name = "bag.empty" andalso not (shadowed name) andalso
                  cvc5_or_neutral () then
            as_cvc5_bag_empty sort
          else
          let
            val checked = check ascribed
            val (expected, expected_surface) =
              typecheck_sort_and_surface context tydict sort
            val _ =
              if checked_sort checked = expected andalso
                 surface_sort_compatible context expected_surface
                   (checked_surface_sort checked) then ()
              else
                type_error "typecheck_term" context (loc_of term_ast)
                  (SOME expected) (SOME (checked_sort checked))
                  "qualified identifier sort ascription mismatch"
          in
            checked_term_with_surface_sort expected_surface
              (checked_term checked)
          end
      | TermAscribed (term, sort) =>
          let
            val checked = check term
            val (expected, expected_surface) =
              typecheck_sort_and_surface context tydict sort
            val _ =
              if checked_sort checked = expected andalso
                 surface_sort_compatible context expected_surface
                   (checked_surface_sort checked) then ()
              else
                type_error "typecheck_term" context (loc_of term_ast)
                  (SOME expected) (SOME (checked_sort checked))
                  "qualified identifier sort ascription mismatch"
          in
            checked_term_with_surface_sort expected_surface
              (checked_term checked)
          end
      | TermLet (bindings, body) =>
          let
            val checked_bindings =
              List.map (fn (name, body) =>
                let val checked = check body
                in
                  (located_string_node name,
                   Term.mk_var (located_string_node name, checked_sort checked),
                   checked_term checked, checked_surface_sort checked)
                end) bindings
            val (tmdict, sigdict) =
              List.foldl
                (fn ((name, var, _, surface), env) =>
                  add_local_signature ((name, var, surface), env))
                (tmdict, sigdict) checked_bindings
            val body_checked =
              typecheck_term_with_options elaborate_datatypes context
                (tydict, tmdict, sigdict) body
            val term_bindings = List.map
              (fn (name, var, value, _) => (name, var, value))
              checked_bindings
            val t = (#mk_let smtlib_cfg) (term_bindings,
              checked_term body_checked)
          in
            checked_term_with_surface_sort
              (checked_surface_sort body_checked) t
          end
      | TermMatch (scrutinee, branches) =>
          typecheck_match elaborate_datatypes context env (loc_of term_ast)
            scrutinee branches
      | TermForall (vars, body) =>
          typecheck_binder_with_options elaborate_datatypes context env
            term_ast vars body boolSyntax.list_mk_forall
            (fn (guards, body) =>
              boolSyntax.mk_imp (boolSyntax.list_mk_conj guards, body))
      | TermExists (vars, body) =>
          typecheck_binder_with_options elaborate_datatypes context env
            term_ast vars body boolSyntax.list_mk_exists
            (fn (guards, body) =>
              boolSyntax.mk_conj (boolSyntax.list_mk_conj guards, body))
      | TermLambda (vars, body) =>
          let
            val _ = note_surface_event context LambdaUsed
          in
            typecheck_lambda_with_options elaborate_datatypes context env
              vars body
          end
      | TermAnnotated (term, _) =>
          check term
    end

  and typecheck_binder_with_options elaborate_datatypes context
      (tydict, tmdict, sigdict) term_ast vars body mk_binder relativize =
    let
      val vars = List.map (checked_sorted_var context tydict) vars
      val (tmdict, sigdict) =
        List.foldl add_local_signature (tmdict, sigdict) vars
      val body_checked =
        typecheck_term_with_options elaborate_datatypes context
          (tydict, tmdict, sigdict) body
      val body = expect_checked_sort "typecheck_binder" context (loc_of body)
        Type.bool body_checked
      val bound_vars = List.map (fn (_, var, _) => var) vars
      val guards =
        if #solver context = SOME "cvc5" then
          List.mapPartial
            (fn (_, var, surface) =>
              if is_set_surface surface then
                SOME (pred_setSyntax.mk_finite var)
              else if is_bag_surface surface then
                SOME (finite_bag_term var)
              else NONE)
            vars
        else []
      val body = if List.null guards then body else relativize (guards, body)
    in
      checked_term_of
        (mk_binder (bound_vars, body))
    end

  and typecheck_lambda_with_options elaborate_datatypes context
      (tydict, tmdict, sigdict) vars body =
    let
      fun reject_duplicates _ [] = ()
        | reject_duplicates seen (sorted_var :: rest) =
            (case node_of sorted_var of
               SortedVar (name, _) =>
                 let val name_text = located_string_node name
                 in
                   if HOLset.member (seen, name_text) then
                     type_error "typecheck_lambda" context (loc_of name)
                       NONE NONE
                       ("duplicate lambda binder '" ^ name_text ^ "'")
                   else reject_duplicates (HOLset.add (seen, name_text)) rest
                 end)
      val _ = reject_duplicates (HOLset.empty String.compare) vars
      val vars = List.map (checked_sorted_var context tydict) vars
      val (tmdict, sigdict) =
        List.foldl add_local_signature (tmdict, sigdict) vars
      val body_checked =
        typecheck_term_with_options elaborate_datatypes context
          (tydict, tmdict, sigdict) body
      (* cvc5 lambdas range only over finite Set/Bag values.  Make their HOL
         extension outside that domain uniform, so function equality cannot
         distinguish cvc5-equivalent lambdas on infinite collections. *)
      val guards =
        if #solver context = SOME "cvc5" then
          List.mapPartial
            (fn (_, var, surface) =>
              if is_set_surface surface then SOME (pred_setSyntax.mk_finite var)
              else if is_bag_surface surface then SOME (finite_bag_term var)
              else NONE)
            vars
        else []
      val body = checked_term body_checked
      val body =
        if List.null guards then body
        else boolSyntax.mk_cond (boolSyntax.list_mk_conj guards, body,
          boolSyntax.mk_arb (Term.type_of body))
    in
      checked_term_with_surface_sort
        (map_surface (List.map (fn (_, _, domain) => domain) vars)
          (checked_surface_sort body_checked))
        (Term.list_mk_abs (List.map (fn (_, var, _) => var) vars, body))
    end

  fun typecheck_define_sort context tydict name params body =
    let
      fun add_param (param, (tydict, param_tys)) =
        let
          val pname = located_string_node param
          val ty = Type.gen_tyvar ()
          fun parsefn token indices args =
            if List.null indices andalso List.null args then ty
            else SmtLib_Theories.decline ("<" ^ pname ^ ">") "wrong number of arguments"
        in
          (Library.extend_dict ((pname, parsefn), tydict),
           (pname, ty) :: param_tys)
        end
      val alias_name = located_string_node name
      val shadowed_names = List.map located_string_node params
      fun mentions_alias name =
        name = alias_name andalso
        not (List.exists (Lib.equal name) shadowed_names)
      fun sort_mentions_alias sort =
        case node_of sort of
          SortIdentifier n => mentions_alias n
        | SortIndexed (head, _) =>
            mentions_alias (located_string_node head)
        | SortApply (head, args) =>
            mentions_alias (located_string_node head) orelse
            List.exists sort_mentions_alias args
      val _ =
        if sort_mentions_alias body then
          type_error "typecheck_define_sort" context (loc_of body) NONE NONE
            "recursive sort alias"
        else ()
      val (temp_tydict, param_tys) =
        List.foldl add_param (tydict, []) params
      val param_tys = List.rev param_tys
      val body_tree as CheckedSort (body_ty, _) =
        typecheck_sort_tree context temp_tydict body
      (* Parameters shadow aliases in both sort representations. *)
      val body_surface = with_shadowed_surface_aliases shadowed_names
        (fn () => surface_sort_of_checked_ast context temp_tydict
          (SOME body_tree) body)
      val _ =
        if #solver context = SOME "cvc5" andalso
           nested_collection_surface body_surface then
          type_error "typecheck_define_sort" context (loc_of body) NONE NONE
            "nested cvc5 Set/Bag sort aliases are unsupported"
        else ()
      fun parsefn token indices args =
        if List.null indices andalso List.length args = List.length param_tys then
          let
            val subst = ListPair.map
              (fn ((_, param_ty), arg_ty) =>
                {redex = param_ty, residue = arg_ty})
              (param_tys, args)
          in
            Type.type_subst subst body_ty
          end
        else
          SmtLib_Theories.decline ("<" ^ alias_name ^ ">") "wrong number of arguments"
    in
      surface_aliases () := Redblackmap.insert
        (!(surface_aliases ()), alias_name, (param_tys, body_surface));
      Library.extend_dict ((alias_name, parsefn), tydict)
    end

  fun typecheck_declare_sort context name arity tydict =
    let
      val sort_name = located_string_node name
      val arity_text = located_string_node arity
      val arity =
        case Int.fromString arity_text of
          SOME n =>
            if n < 0 then type_error "typecheck_declare_sort" context
              (loc_of arity) NONE NONE
              ("declare-sort arity for '" ^ sort_name ^ "' must be non-negative")
            else n
        | NONE => type_error "typecheck_declare_sort" context (loc_of arity)
            NONE NONE
            ("declare-sort arity for '" ^ sort_name ^
             "' must be a numeral, got '" ^ arity_text ^ "'")
      val parsefn = declared_sort_parsefn sort_name arity
    in
      Library.extend_dict ((sort_name, parsefn), tydict)
    end

  fun datatype_type datatype_name args =
    let
      val tag_ty = Type.mk_vartype ("'smtlib_dt_" ^ datatype_name)
    in
      case args of
        [] => tag_ty
      | _ => List.foldl
          (fn (arg, acc) => Type.mk_type ("prod", [acc, arg]))
          tag_ty args
    end

  fun datatype_arity context loc datatype_name arity_text =
    case Int.fromString arity_text of
      SOME n =>
        if n < 0 then
          type_error "typecheck_declare_datatype" context loc NONE NONE
            ("declare-datatypes arity for '" ^ datatype_name ^
             "' must be non-negative")
        else n
    | NONE =>
        type_error "typecheck_declare_datatype" context loc NONE NONE
          ("declare-datatypes arity for '" ^ datatype_name ^
           "' must be a numeral, got '" ^ arity_text ^ "'")

  fun extend_datatype_sort context name arity tydict =
    let
      val datatype_name = located_string_node name
      fun parse_ty token indices args =
        if List.null indices andalso List.length args = arity then
          datatype_type datatype_name args
        else SmtLib_Theories.decline ("<" ^ datatype_name ^ ">") "wrong number of arguments"
    in
      Library.extend_dict ((datatype_name, parse_ty), tydict)
    end

  fun add_datatype_params params tydict =
    List.foldl
      (fn (param, tydict) =>
        let
          val pname = located_string_node param
          val ty = Type.mk_vartype ("'" ^ pname)
          fun parsefn token indices args =
            if List.null indices andalso List.null args then ty
            else SmtLib_Theories.decline ("<" ^ pname ^ ">") "wrong number of arguments"
        in
          Library.extend_dict ((pname, parsefn), tydict)
        end)
      tydict params

  fun typecheck_datatype_body context datatype_name decl
      (tydict, tmdict, sigdict) =
    let
      val datatype_name_s = located_string_node datatype_name
      fun param_type param =
        Type.mk_vartype ("'" ^ located_string_node param)

      fun add_constructor tydict (ctor, (tmdict, sigdict)) =
        case node_of ctor of
          DatatypeConstructor (ctor_name, _, selectors) =>
            let
              val datatype_ty =
                case node_of decl of
                  DatatypeDecl (params, _) =>
                    datatype_type datatype_name_s (List.map param_type params)
              val ctor_name_s = located_string_node ctor_name
              val param_tys =
                case node_of decl of
                  DatatypeDecl (params, _) => List.map param_type params
              fun polymorphic_surface surface_sort =
                case surface_sort of
                  RigidSort ty =>
                    if List.exists (fn param => same_sort param ty) param_tys then
                      PolySort ty
                    else RigidSort ty
                | ConstructorSort (ty, args) =>
                    ConstructorSort (ty, List.map polymorphic_surface args)
                | MapSort (rank, domain, range) =>
                    MapSort (rank, polymorphic_surface domain,
                      polymorphic_surface range)
                | ArraySort (index, element) =>
                    ArraySort (polymorphic_surface index,
                      polymorphic_surface element)
                | PolySort ty => PolySort ty
              fun selector_info selector =
                case node_of selector of
                  DatatypeSelector (selector_name, selector_sort) =>
                    let
                      val (selector_ty, selector_surface) =
                        typecheck_sort_and_surface context tydict selector_sort
                    in
                      (located_string_node selector_name, selector_ty,
                       polymorphic_surface selector_surface)
                    end
              val selectors = List.map selector_info selectors
              val arg_tys = List.map #2 selectors
              val arg_surface = List.map #3 selectors
              val datatype_surface =
                if List.null param_tys then RigidSort datatype_ty
                else ConstructorSort (datatype_ty, List.map PolySort param_tys)
              val ctor_tm = Term.mk_var (ctor_name_s,
                boolSyntax.list_mk_fun (arg_tys, datatype_ty))
              val (tmdict, sigdict) =
                add_term_signature PlaceholderConstructor ctor_name_s ctor_tm
                  arg_tys arg_surface datatype_ty datatype_surface
                  (tmdict, sigdict)

              fun add_selector
                  ((selector_name, selector_ty, selector_surface),
                   (tmdict, sigdict)) =
                let
                  val selector_tm = Term.mk_var (selector_name,
                    Type.--> (datatype_ty, selector_ty))
                in
                  add_value_term_signature_with_surface selector_name
                    selector_tm [datatype_ty] [datatype_surface]
                    selector_ty selector_surface (tmdict, sigdict)
                end

              fun tester_parse token indices args =
                case (indices, args) of
                  ([index], [arg]) =>
                    let
                      val index_name = Lib.fst (Term.dest_var index)
                      val subst = Type.match_type datatype_ty (Term.type_of arg)
                    in
                      if index_name = ctor_name_s then
                        Term.list_mk_comb
                          (Term.mk_var ("is_" ^ ctor_name_s,
                             Type.--> (Type.type_subst subst datatype_ty,
                               Type.bool)),
                           [arg])
                      else
                        SmtLib_Theories.decline
                          ("<is " ^ ctor_name_s ^ ">")
                          "tester constructor mismatch"
                    end
                | _ => SmtLib_Theories.decline
                    ("<is " ^ ctor_name_s ^ ">")
                    "one constructor index and one argument expected"
              val tmdict = Library.extend_dict (("is", tester_parse), tmdict)
            in
              List.foldl add_selector (tmdict, sigdict) selectors
            end
    in
      case node_of decl of
        DatatypeDecl (params, constructors) =>
          let
            val constructor_tydict = add_datatype_params params tydict
            val shadowed_names = List.map located_string_node params
            val (tmdict, sigdict) =
              with_shadowed_surface_aliases shadowed_names (fn () =>
                List.foldl (add_constructor constructor_tydict)
                  (tmdict, sigdict) constructors)
          in
            (tydict, tmdict, sigdict)
          end
    end

  fun real_datatype_sort_parsefn smt_name base_ty token indices args =
    let
      val {Thy, Tyop, Args} = Type.dest_thy_type base_ty
      val arity = List.length Args
      fun arity_error actual =
        SmtLib_Theories.decline ("<" ^ smt_name ^ ">")
          ("datatype arity mismatch for '" ^ smt_name ^ "': expected " ^
           Int.toString arity ^ ", actual " ^ Int.toString actual)
    in
      if not (List.null indices) then
        SmtLib_Theories.decline ("<" ^ smt_name ^ ">")
          ("datatype sort '" ^ smt_name ^ "' does not take indices")
      else if List.length args = arity then
        if arity = 0 then base_ty
        else Type.mk_thy_type {Thy = Thy, Tyop = Tyop, Args = args}
      else
        arity_error (List.length args)
    end

  fun add_real_datatype_type ({smt_name, hol_type}: datatype_type_entry,
      tydict) =
    Library.extend_dict
      ((smt_name, real_datatype_sort_parsefn smt_name hol_type), tydict)

  fun add_real_datatype_constructor
      ({smt_name, term, ...}: datatype_constructor_entry,
       (tmdict, sigdict)) =
    let
      val (domain, range) = boolSyntax.strip_fun (Term.type_of term)
    in
      add_value_term_signature_with_surface smt_name term domain
        (List.map PolySort domain) range (PolySort range) (tmdict, sigdict)
    end

  fun add_real_datatype_selector mk_selector_case
      ({smt_name, constructor, domain, range}: datatype_selector_entry,
       tmdict) =
    let
      fun parsefn token indices args =
        case (indices, args) of
          ([], [arg]) =>
            let
              val _ = Type.match_type domain (Term.type_of arg)
            in
              mk_selector_case {
                selector = smt_name,
                constructor = constructor,
                scrutinee = arg
              }
            end
        | _ => SmtLib_Theories.decline ("<" ^ smt_name ^ ">")
            "one datatype selector argument expected"
    in
      Library.extend_dict ((smt_name, parsefn), tmdict)
    end

  fun add_real_datatype_tester mk_tester_case tmdict =
    let
      fun constructor_index_name index =
        Lib.fst (Term.dest_var index)
        handle Feedback.HOL_ERR _ => Lib.fst (Term.dest_const index)
      fun parsefn token indices args =
        case (indices, args) of
          ([index], [arg]) =>
            mk_tester_case {
              constructor = constructor_index_name index,
              scrutinee = arg
            }
        | _ => SmtLib_Theories.decline "<is>"
            "one constructor index and one datatype tester argument expected"
    in
      Library.extend_dict (("is", parsefn), tmdict)
    end

  fun install_real_datatype_elaboration
      ({types, constructors, selectors, mk_selector_case, mk_tester_case}:
         datatype_elaboration_result)
      (tydict, tmdict, sigdict) =
    let
      val tydict = List.foldl add_real_datatype_type tydict types
      val (tmdict, sigdict) =
        List.foldl add_real_datatype_constructor
          (tmdict, sigdict) constructors
      val tmdict =
        List.foldl (add_real_datatype_selector mk_selector_case)
          tmdict selectors
      val tmdict = add_real_datatype_tester mk_tester_case tmdict
    in
      (tydict, tmdict, sigdict)
    end

  fun require_datatype_elaborator context loc =
    case !datatype_elaborator of
      SOME hooks => hooks
    | NONE =>
        type_error "typecheck_declare_datatype" context loc NONE NONE
          "datatype elaboration requested before SmtLib_Datatypes was loaded"

  fun check_elaborated_datatype_surface context tydict decl =
    let
      val parameters =
        case node_of decl of DatatypeDecl (params, _) => params
      fun shadows_alias name =
        List.exists (fn param => located_string_node param = name) parameters
      fun contains_collection_surface surface =
        is_set_surface surface orelse is_bag_surface surface orelse
        nested_collection_surface surface
      fun alias_contains_collection name =
        if shadows_alias name then false
        else
          case Redblackmap.peek (!(surface_aliases ()), name) of
            SOME (_, surface) => contains_collection_surface surface
          | NONE => false
      fun contains_collection sort =
        case node_of sort of
          SortIdentifier name => alias_contains_collection name
        | SortApply (head, args) =>
            located_string_node head = "Set" orelse
            located_string_node head = "Bag" orelse
            alias_contains_collection (located_string_node head) orelse
            List.exists contains_collection args
        | _ => false
      fun check_sort sort =
        let
          val _ =
            if #solver context = SOME "cvc5" andalso
               contains_collection sort then
              type_error "typecheck_declare_datatype" context (loc_of sort)
                NONE NONE "cvc5 datatype Set/Bag fields are unsupported"
            else ()
        in
          case node_of sort of
            SortApply (head, args) =>
              let
                val _ =
                  if located_string_node head <> "->" then ()
                  else if List.length args >= 2 then
                    note_arrow_sort_used context
                  else
                    type_error "typecheck_sort" context (loc_of sort) NONE NONE
                      ("function sort '->' expects at least one domain sort " ^
                       "and one range sort")
              in
                List.app check_sort args
              end
          | _ => ()
        end
      fun check_selector selector =
        case node_of selector of DatatypeSelector (_, sort) => check_sort sort
      fun check_constructor constructor =
        case node_of constructor of
          DatatypeConstructor (_, _, selectors) =>
            List.app check_selector selectors
    in
      case node_of decl of
        DatatypeDecl (_, constructors) =>
          List.app check_constructor constructors
    end

  fun typecheck_declare_datatype elaborate_datatypes context name decl
      (tydict, tmdict, sigdict) =
    let
      val _ = check_elaborated_datatype_surface context tydict decl
      val arity =
        case node_of decl of
          DatatypeDecl (params, _) => List.length params
      val result =
        if elaborate_datatypes then
          SOME (#define_datatype
            (require_datatype_elaborator context (loc_of name)) (name, decl))
        else NONE
      val tydict =
        if elaborate_datatypes then tydict
        else extend_datatype_sort context name arity tydict
    in
      case result of
        SOME elaboration =>
          install_real_datatype_elaboration elaboration
            (tydict, tmdict, sigdict)
      | NONE =>
          typecheck_datatype_body context name decl (tydict, tmdict, sigdict)
    end

  fun typecheck_declare_datatypes elaborate_datatypes context bindings decls
      (tydict, tmdict, sigdict) =
    let
      val _ =
        if List.length bindings = List.length decls then ()
        else type_error "typecheck_declare_datatypes" context
          (case bindings of b :: _ => loc_of b
           | [] => (case decls of d :: _ => loc_of d
                    | [] => raise ERR "typecheck_declare_datatypes"
                        "empty declare-datatypes command"))
          NONE NONE
          "datatype binding count does not match datatype declaration count"

      fun binding_info binding =
        case node_of binding of
          DatatypeBinding (name, arity) =>
            (name, datatype_arity context (loc_of arity)
               (located_string_node name) (located_string_node arity))

      val infos = List.map binding_info bindings

      fun check_decl_arity ((name, arity), decl) =
        case node_of decl of
          DatatypeDecl (params, _) =>
            if arity = List.length params then ()
            else type_error "typecheck_declare_datatypes" context (loc_of decl)
              NONE NONE
              ("declare-datatypes arity for '" ^ located_string_node name ^
               "': expected " ^ Int.toString arity ^ ", actual " ^
               Int.toString (List.length params))

      val _ = List.app check_decl_arity (ListPair.zip (infos, decls))

      val _ = List.app
        (check_elaborated_datatype_surface context tydict) decls
      val tydict =
        if elaborate_datatypes then tydict
        else
          List.foldl
            (fn ((name, arity), tydict) =>
              extend_datatype_sort context name arity tydict)
            tydict infos
      fun add_one ((name, _), decl, (tydict, tmdict, sigdict)) =
        typecheck_datatype_body context name decl (tydict, tmdict, sigdict)
    in
      if elaborate_datatypes then
        let
          val hooks =
            require_datatype_elaborator context
              (case bindings of b :: _ => loc_of b
               | [] => (case decls of d :: _ => loc_of d
                        | [] => raise ERR "typecheck_declare_datatypes"
                            "empty declare-datatypes command"))
          val result = #define_datatypes hooks (bindings, decls)
        in
          install_real_datatype_elaboration result (tydict, tmdict, sigdict)
        end
      else
        ListPair.foldl add_one (tydict, tmdict, sigdict) (infos, decls)
    end

  fun mk_definition tm vars definiens =
    let
      val vars = List.map #2 vars
      val equation =
        boolSyntax.mk_eq (Term.list_mk_comb (tm, vars), definiens)
    in
      boolSyntax.list_mk_forall (vars, equation)
    end

  fun define_typechecked_fun context loc name vars range_type range_surface
      definiens (tmdict, sigdict) =
    let
      val _ = reject_duplicate_definition context loc name sigdict
      val domain_types = List.map (Term.type_of o #2) vars
      val domain_surface = List.map #3 vars
      val (tm, tmdict, sigdict) =
        add_value_signature_with_surface name domain_types domain_surface
          range_type range_surface (tmdict, sigdict)
      val definition = mk_definition tm vars definiens
    in
      (tmdict, sigdict, definition)
    end

  fun add_sorted_vars_to_env vars (tmdict, sigdict) =
    List.foldl add_local_signature (tmdict, sigdict) vars

  fun typecheck_definition_body elaborate_datatypes context loc body
      (tydict, tmdict, sigdict) vars range_type range_surface =
    let
      val (body_tmdict, body_sigdict) =
        add_sorted_vars_to_env vars (tmdict, sigdict)
      val body_checked =
        typecheck_term_with_options elaborate_datatypes context
          (tydict, body_tmdict, body_sigdict) body
    in
      expect_checked_surface_sort "typecheck_definition_body" context loc
        range_type range_surface body_checked
    end

  fun typecheck_define_const elaborate_datatypes context name sort body
      (tydict, tmdict, sigdict) =
    let
      val name_loc = loc_of name
      val name = located_string_node name
      val _ = reject_duplicate_definition context name_loc name sigdict
      val (range_type, range_surface) =
        typecheck_sort_and_surface context tydict sort
      val _ = reject_nested_cvc5_collection context (loc_of sort) range_surface
      val body_checked =
        typecheck_term_with_options elaborate_datatypes context
          (tydict, tmdict, sigdict) body
      val body_term = expect_checked_surface_sort "typecheck_define_const"
        context (loc_of body) range_type range_surface body_checked
      val (tmdict, sigdict, definition) =
        define_typechecked_fun context name_loc name [] range_type
          range_surface body_term
          (tmdict, sigdict)
    in
      (tmdict, sigdict, definition)
    end

  fun typecheck_define_fun elaborate_datatypes context name sorted_vars range body
      (tydict, tmdict, sigdict) =
    let
      val name_loc = loc_of name
      val name = located_string_node name
      val _ = reject_duplicate_definition context name_loc name sigdict
      fun term_mentions_name term =
        case node_of term of
          TermIdentifier n => n = name
        | TermString _ => false
        | TermIndexed (head, indices) =>
            located_string_node head = name orelse
            List.exists term_mentions_name indices
        | TermApply (head, args) =>
            term_mentions_name head orelse List.exists term_mentions_name args
        | TermApplyOperator (_, head, args) =>
            term_mentions_name head orelse List.exists term_mentions_name args
        | TermAscribed (term, _) => term_mentions_name term
        | TermLet (bindings, body) =>
            List.exists (term_mentions_name o Lib.snd) bindings orelse
            term_mentions_name body
        | TermMatch (scrutinee, branches) =>
            let
              fun branch_mentions branch =
                case node_of branch of
                  MatchCase (_, body) => term_mentions_name body
            in
              term_mentions_name scrutinee orelse
              List.exists branch_mentions branches
            end
        | TermForall (_, body) => term_mentions_name body
        | TermExists (_, body) => term_mentions_name body
        | TermLambda (_, body) => term_mentions_name body
        | TermAnnotated (term, _) => term_mentions_name term
      val _ =
        if term_mentions_name body then
          type_error "typecheck_define_fun" context (loc_of body) NONE NONE
            "recursive self-reference"
        else ()
      val (range_type, range_surface) =
        typecheck_sort_and_surface context tydict range
      val _ = reject_nested_cvc5_collection context (loc_of range) range_surface
      val vars = List.map (checked_sorted_var context tydict) sorted_vars
      val body_term =
        typecheck_definition_body elaborate_datatypes context (loc_of body)
          body (tydict, tmdict, sigdict) vars range_type range_surface
      val (tmdict, sigdict, definition) =
        define_typechecked_fun context name_loc name vars range_type
          range_surface body_term
          (tmdict, sigdict)
    in
      (tmdict, sigdict, definition)
    end

  fun typecheck_define_fun_rec elaborate_datatypes context name sorted_vars
      range body
      (tydict, tmdict, sigdict) =
    let
      val name_loc = loc_of name
      val name = located_string_node name
      val _ = reject_duplicate_definition context name_loc name sigdict
      val (range_type, range_surface) =
        typecheck_sort_and_surface context tydict range
      val _ = reject_nested_cvc5_collection context (loc_of range) range_surface
      val vars = List.map (checked_sorted_var context tydict) sorted_vars
      val domain_types = List.map (Term.type_of o #2) vars
      val domain_surface = List.map #3 vars
      val (tm, tmdict, sigdict) =
        add_value_signature_with_surface name domain_types domain_surface
          range_type range_surface (tmdict, sigdict)
      val body_term =
        typecheck_definition_body elaborate_datatypes context (loc_of body)
          body (tydict, tmdict, sigdict) vars range_type range_surface
      val definition = mk_definition tm vars body_term
    in
      (tmdict, sigdict, definition)
    end

  fun typecheck_define_funs_rec elaborate_datatypes context sigs bodies
      (tydict, tmdict, sigdict) =
    let
      val _ =
        if List.length sigs = List.length bodies then ()
        else raise ERR "typecheck_script"
          "malformed recursive definition block: function signature count does not match body count"

      fun add_signature_from_ast (sig_ast, (tmdict, sigdict, specs)) =
        case node_of sig_ast of
          FunctionSignature (name, sorted_vars, range) =>
            let
              val name_loc = loc_of name
              val name = located_string_node name
              val _ = reject_duplicate_definition context name_loc name sigdict
              val (range_type, range_surface) =
                typecheck_sort_and_surface context tydict range
              val _ = reject_nested_cvc5_collection context (loc_of range)
                range_surface
              val vars =
                List.map (checked_sorted_var context tydict) sorted_vars
              val domain_types = List.map (Term.type_of o #2) vars
              val domain_surface = List.map #3 vars
              val (tm, tmdict, sigdict) =
                add_value_signature_with_surface name domain_types
                  domain_surface range_type range_surface
                  (tmdict, sigdict)
            in
              (tmdict, sigdict,
               {tm = tm, vars = vars, range = range_type,
                range_surface = range_surface} :: specs)
            end

      val (tmdict, sigdict, specs) =
        List.foldl add_signature_from_ast (tmdict, sigdict, []) sigs
      val specs = List.rev specs

      fun make_def ({tm, vars, range, range_surface}, body) =
        let
          val body_term =
            typecheck_definition_body elaborate_datatypes context (loc_of body)
              body (tydict, tmdict, sigdict) vars range range_surface
        in
          mk_definition tm vars body_term
        end

      val definitions = ListPair.map make_def (specs, bodies)
    in
      (tmdict, sigdict, definitions)
    end

  fun named_attribute attrs =
    let
      fun sexp_atom sexp =
        case node_of sexp of
          SexpAtom atom => SOME atom
        | _ => NONE
      fun scan [] = NONE
        | scan (x :: y :: rest) =
            if sexp_atom x = SOME ":named" then sexp_atom y
            else scan (y :: rest)
        | scan _ = NONE
    in
      scan attrs
    end

  fun split_assertion_term term =
    case node_of term of
      TermAnnotated (body, attrs) => (body, named_attribute attrs)
    | _ => (term, NONE)

  fun typecheck_bool_terms elaborate_datatypes context env fn_name terms =
    List.map (fn term =>
      let
        val checked =
          typecheck_term_with_options elaborate_datatypes context env term
      in
        if checked_sort checked = Type.bool then checked_term checked
        else
          type_error fn_name context (loc_of term) (SOME Type.bool)
            (SOME (checked_sort checked))
            "assumption literal must have Bool sort"
      end) terms

  fun typecheck_command dictionary_logic metadata_index
      typechecked_check_sat_query record_underscore_apply
      ({solver, elaborate_datatypes, ...}: typecheck_options) command state =
    let
      fun parsedicts_for_solver logic =
        case solver of
          SOME target => SmtLib_Logics.parsedicts_of_solver_logic target logic
        | NONE => SmtLib_Logics.parsedicts_of_any_solver_logic logic
      fun context command =
        let
          val {logic, surface_flags, ...} = dest_typecheck_state command state
          val index = metadata_index (dictionary_logic (visible_logic logic))
        in
          command_context solver surface_flags index
            record_underscore_apply command
        end
      fun finish state = SOME state
      fun cvc5_set_surface surface =
        #solver (context "set declaration") = SOME "cvc5" andalso
        is_set_surface surface
      fun cvc5_bag_surface surface =
        #solver (context "bag declaration") = SOME "cvc5" andalso
        is_bag_surface surface
      fun reject_nested_cvc5_collection command sort surface =
        if #solver (context command) = SOME "cvc5" andalso
           nested_collection_surface surface then
          type_error "parse_commands" (context command) (loc_of sort)
            NONE NONE "nested cvc5 Set/Bag sorts are unsupported"
        else ()
      fun parsedicts_for logic =
        parsedicts_for_solver (dictionary_logic logic)
      fun add_finite_definition name command_state =
        let
          val (_, _, sigdict) = current_typecheck_dicts command_state
          val sig_entry =
            case peek_signatures (sigdict, name) of
              SOME (entry :: _) => entry
            | _ => raise ERR "add_finite_definition" "missing definition"
          val {tm, domain, domain_surface, range_surface, ...} = sig_entry
        in
          if cvc5_set_surface range_surface then
            add_typechecked_finite_set tm domain domain_surface command_state
          else if cvc5_bag_surface range_surface then
            add_typechecked_finite_bag tm domain domain_surface command_state
          else command_state
        end
      fun typecheck_define_fun_command command_name name vars range body state =
        let
          val command_state = dest_typecheck_state command_name state
          val (tydict, tmdict, sigdict) =
            current_typecheck_dicts command_state
          val (tmdict, sigdict, def) =
            typecheck_define_fun elaborate_datatypes (context command_name)
              name vars range body (tydict, tmdict, sigdict)
          val command_state = update_current_typecheck_dicts
            (tydict, tmdict, sigdict) command_state
          val command_state = add_typechecked_definition def command_state
        in
          finish (add_finite_definition (located_string_node name) command_state)
        end
      fun add_definitions definitions command_state =
        List.foldl
          (fn (def, state) => add_typechecked_definition def state)
          command_state definitions
    in
      case node_of command of
      CmdSetInfo _ => state
    | CmdSetOption _ =>
          if has_active_typecheck_state state then
            raise ERR "typecheck_script"
              "set-option after logic or assertions"
          else state
      | CmdSetLogic logic =>
          let
            val _ = not (has_active_typecheck_state state) orelse
              raise ERR "typecheck_script"
                "duplicate set-logic: set-logic issued more than once"
            val logic_name = located_string_node logic
            val _ = surface_aliases () := empty_surface_aliases
            val _ = surface_alias_frames () := []
            val (tydict, tmdict) = parsedicts_for logic_name
          in
            finish (new_typecheck_state_with_queries logic_name tydict tmdict
              [])
          end
      | CmdGetInfo option =>
          let
            val command_state = dest_typecheck_state "get-info" state
          in
            finish (add_typechecked_query
              (QueryGetInfo (located_string_node option)) command_state)
          end
      | CmdGetOption option =>
          let
            val command_state = dest_typecheck_state "get-option" state
          in
            finish (add_typechecked_query
              (QueryGetOption (located_string_node option)) command_state)
          end
      | CmdDeclareSort (name, arity) =>
          let
            val command_state =
              dest_typecheck_state "declare-sort" state
            val (tydict, tmdict, sigdict) =
              current_typecheck_dicts command_state
            val tydict = typecheck_declare_sort (context "declare-sort")
              name arity tydict
          in
            finish (update_current_typecheck_dicts
              (tydict, tmdict, sigdict) command_state)
          end
      | CmdDefineSort (name, params, body) =>
          let
            val command_state =
              dest_typecheck_state "define-sort" state
            val (tydict, tmdict, sigdict) =
              current_typecheck_dicts command_state
            val tydict = typecheck_define_sort (context "define-sort")
              tydict name params body
          in
            finish (update_current_typecheck_dicts
              (tydict, tmdict, sigdict) command_state)
          end
      | CmdDeclareConst (name, sort) =>
          let
            val command_state =
              dest_typecheck_state "declare-const" state
            val (tydict, tmdict, sigdict) =
              current_typecheck_dicts command_state
            val range = typecheck_sort (context "declare-const") tydict sort
            val name_text = located_string_node name
            val _ = reject_duplicate_signature (context "declare-const")
              (loc_of name) name_text [] range sigdict
            val range_surface =
              surface_sort_of_ast (context "declare-const") tydict sort
            val _ = reject_nested_cvc5_collection "declare-const" sort
              range_surface
            val (set_tm, tmdict, sigdict) =
              add_value_signature_with_surface name_text [] [] range
                range_surface (tmdict, sigdict)
            val command_state = update_current_typecheck_dicts
              (tydict, tmdict, sigdict) command_state
            val command_state =
              if cvc5_set_surface range_surface then
                add_typechecked_finite_set set_tm [] [] command_state
              else if cvc5_bag_surface range_surface then
                add_typechecked_finite_bag set_tm [] [] command_state
              else command_state
          in
            finish command_state
          end
      | CmdDeclareFun (name, domain, range) =>
          let
            val command_state =
              dest_typecheck_state "declare-fun" state
            val (tydict, tmdict, sigdict) =
              current_typecheck_dicts command_state
            val domain_asts = domain
            val domain_surface = List.map
              (surface_sort_of_ast (context "declare-fun") tydict) domain
            val domain = List.map
              (typecheck_sort (context "declare-fun") tydict) domain
            val range_surface =
              surface_sort_of_ast (context "declare-fun") tydict range
            val range_ty =
              typecheck_sort (context "declare-fun") tydict range
            val _ = List.app (fn (sort, surface) =>
              reject_nested_cvc5_collection "declare-fun" sort surface)
              (ListPair.zip (domain_asts, domain_surface))
            val _ = reject_nested_cvc5_collection "declare-fun" range
              range_surface
            val name_text = located_string_node name
            val _ = reject_duplicate_signature (context "declare-fun")
              (loc_of name) name_text domain range_ty sigdict
            val (set_tm, tmdict, sigdict) =
              add_value_signature_with_surface name_text domain domain_surface
                range_ty range_surface (tmdict, sigdict)
            val command_state = update_current_typecheck_dicts
              (tydict, tmdict, sigdict) command_state
            val command_state =
              if cvc5_set_surface range_surface then
                add_typechecked_finite_set set_tm domain domain_surface
                  command_state
              else if cvc5_bag_surface range_surface then
                add_typechecked_finite_bag set_tm domain domain_surface
                  command_state
              else command_state
          in
            finish command_state
          end
      | CmdDefineConst (name, sort, body) =>
          let
            val command_state =
              dest_typecheck_state "define-const" state
            val (tydict, tmdict, sigdict) =
              current_typecheck_dicts command_state
            val (tmdict, sigdict, def) =
              typecheck_define_const elaborate_datatypes
                (context "define-const") name sort body
                (tydict, tmdict, sigdict)
            val command_state = update_current_typecheck_dicts
              (tydict, tmdict, sigdict) command_state
          in
            finish (add_finite_definition (located_string_node name)
              (add_typechecked_definition def command_state))
          end
      | CmdDefineFun (name, vars, range, body) =>
          typecheck_define_fun_command "define-fun" name vars range body state
      | CmdDefineFunRec (name, vars, range, body) =>
          let
            val command_state = dest_typecheck_state "define-fun-rec" state
            val (tydict, tmdict, sigdict) =
              current_typecheck_dicts command_state
            val (tmdict, sigdict, def) =
              typecheck_define_fun_rec elaborate_datatypes
                (context "define-fun-rec")
                name vars range body (tydict, tmdict, sigdict)
            val command_state = update_current_typecheck_dicts
              (tydict, tmdict, sigdict) command_state
          in
            finish (add_finite_definition (located_string_node name)
              (add_typechecked_definition def command_state))
          end
      | CmdDefineFunsRec (sigs, bodies) =>
          let
            val command_state = dest_typecheck_state "define-funs-rec" state
            val (tydict, tmdict, sigdict) =
              current_typecheck_dicts command_state
            val (tmdict, sigdict, definitions) =
              typecheck_define_funs_rec elaborate_datatypes
                (context "define-funs-rec")
                sigs bodies (tydict, tmdict, sigdict)
            val command_state = update_current_typecheck_dicts
              (tydict, tmdict, sigdict) command_state
          in
            finish (List.foldl
              (fn (sig_ast, state) =>
                case node_of sig_ast of
                  FunctionSignature (name, _, _) =>
                    add_finite_definition (located_string_node name) state)
              (add_definitions definitions command_state) sigs)
          end
      | CmdDeclareDatatype (name, decl) =>
          let
            val command_state =
              dest_typecheck_state "declare-datatype" state
            val (tydict, tmdict, sigdict) =
              current_typecheck_dicts command_state
            val (tydict, tmdict, sigdict) =
              typecheck_declare_datatype elaborate_datatypes
                (context "declare-datatype") name decl
                (tydict, tmdict, sigdict)
          in
            finish (update_current_typecheck_dicts
              (tydict, tmdict, sigdict) command_state)
          end
      | CmdDeclareDatatypes (bindings, decls) =>
          let
            val command_state =
              dest_typecheck_state "declare-datatypes" state
            val (tydict, tmdict, sigdict) =
              current_typecheck_dicts command_state
            val (tydict, tmdict, sigdict) =
              typecheck_declare_datatypes elaborate_datatypes
                (context "declare-datatypes")
                bindings decls (tydict, tmdict, sigdict)
          in
            finish (update_current_typecheck_dicts
              (tydict, tmdict, sigdict) command_state)
          end
      | CmdAssert term =>
          let
            val command_state = dest_typecheck_state "assert" state
            val env = current_typecheck_dicts command_state
            val (term, name) = split_assertion_term term
            val checked =
              typecheck_term_with_options elaborate_datatypes
                (context "assert") env term
            val assertion =
              if checked_sort checked = Type.bool then checked_term checked
              else
                type_error "typecheck_assert" (context "assert") (loc_of term)
                  (SOME Type.bool) (SOME (checked_sort checked))
                  "assert term must have Bool sort"
          in
            finish (add_typechecked_assertion assertion name command_state)
          end
      | CmdPush count =>
          let
            val command_state = dest_typecheck_state "push" state
            val count = parse_stack_count "push"
              (Option.map located_string_node count)
          in
            finish (push_typecheck_frames count command_state)
          end
      | CmdPop count =>
          let
            val command_state = dest_typecheck_state "pop" state
            val count = parse_stack_count "pop"
              (Option.map located_string_node count)
          in
            finish (pop_typecheck_frames count command_state)
          end
      | CmdReset =>
          let
            val command_state = dest_typecheck_state "reset" state
            val logic = visible_logic (#logic command_state)
            val (tydict, tmdict) = parsedicts_for logic
          in
            finish (new_typecheck_state_with_queries (reset_logic logic)
              tydict tmdict [])
          end
      | CmdResetAssertions =>
          let
            val command_state =
              dest_typecheck_state "reset-assertions" state
          in
            if solver = SOME "cvc5" then
              let
                val logic = visible_logic (#logic command_state)
                val (tydict, tmdict) = parsedicts_for logic
                val _ = surface_aliases () := empty_surface_aliases
                val _ = surface_alias_frames () := []
              in
                finish (new_typecheck_state_with_queries logic tydict tmdict
                  [])
              end
            else
              finish (reset_typecheck_assertions command_state)
          end
      | CmdCheckSat =>
          let val command_state = dest_typecheck_state "check-sat" state
          in
            finish (add_typechecked_query
              (typechecked_check_sat_query command_state []) command_state)
          end
      | CmdCheckSatAssuming assumptions =>
          let
            val command_state =
              dest_typecheck_state "check-sat-assuming" state
            val assumptions = typecheck_bool_terms elaborate_datatypes
              (context "check-sat-assuming")
              (current_typecheck_dicts command_state)
              "typecheck_check_sat_assuming" assumptions
          in
            finish (add_typechecked_query
              (typechecked_check_sat_query command_state assumptions)
              command_state)
          end
      | CmdGetProof =>
          let val command_state = dest_typecheck_state "get-proof" state
          in finish (add_typechecked_query QueryGetProof command_state) end
      | CmdGetUnsatAssumptions =>
          let
            val command_state =
              dest_typecheck_state "get-unsat-assumptions" state
          in
            finish (add_typechecked_query QueryGetUnsatAssumptions command_state)
          end
      | CmdGetUnsatCore =>
          let
            val command_state = dest_typecheck_state "get-unsat-core" state
          in
            finish (add_typechecked_query QueryGetUnsatCore command_state)
          end
      | CmdGetModel =>
          let
            val command_state = dest_typecheck_state "get-model" state
            val _ = query_warning "get-model" "models are not produced by Z3_TAC"
          in
            finish (add_typechecked_query QueryGetModel command_state)
          end
      | CmdGetValue terms =>
          let
            val command_state = dest_typecheck_state "get-value" state
            val terms = List.map (checked_term o
              typecheck_term_with_options elaborate_datatypes
                (context "get-value")
                (current_typecheck_dicts command_state)) terms
            val _ = query_warning "get-value"
              "term values are not produced by Z3_TAC"
          in
            finish (add_typechecked_query (QueryGetValue terms) command_state)
          end
      | CmdGetAssignment =>
          let
            val command_state = dest_typecheck_state "get-assignment" state
            val _ = query_warning "get-assignment"
              "assignments are not produced by Z3_TAC"
          in
            finish (add_typechecked_query QueryGetAssignment command_state)
          end
      | CmdGetAssertions =>
          let
            val command_state = dest_typecheck_state "get-assertions" state
            val _ = query_warning "get-assertions"
              "assertion output is not produced by Z3_TAC"
          in
            finish (add_typechecked_query QueryGetAssertions command_state)
          end
      | CmdEcho _ => state
      | CmdExit => state
      | CmdUnknown (name, _) =>
          raise ERR "typecheck_script"
            ("unknown command '" ^ located_string_node name ^ "'")
    end

  val default_typecheck_options = {
    dict_logic = NONE,
    solver = NONE,
    elaborate_datatypes = false
  }

  fun typecheck_script_recording_apply record_underscore_apply
      (options : typecheck_options) script
      : checked_script =
    let
      fun dictionary_logic logic = Option.getOpt (#dict_logic options, logic)
      (* A reset can change the active dictionary within one script. *)
      val cached_index = ref NONE
      fun rebuild_index logic =
        let
          val index = build_metadata_index
            (SmtLib_Logics.metadata_of_logic logic)
        in cached_index := SOME (logic, index); index end
      fun metadata_index logic =
        case !cached_index of
          SOME (cached_logic, index) =>
            if logic = cached_logic then index else rebuild_index logic
        | NONE => rebuild_index logic
      val (check_sat, discard_retired) = typechecked_query_snapshots ()
      val check = typecheck_command dictionary_logic metadata_index
        check_sat record_underscore_apply options
      fun loop [] state = finalize_typecheck_state "(end-of-stream)" state
        | loop (command :: rest) state =
            (case node_of command of
               CmdExit => finalize_typecheck_state "exit" state
             | _ =>
                 let
                   val next = check command state
                   val _ = discard_retired command (state, next)
                 in loop rest next end)
    in
      loop script NONE
    end

  fun typecheck_script_with_options options script =
    typecheck_script_recording_apply (fn _ => ()) options script

  (* Checked drivers use the wider dictionary only to report fragment
     violations. Keep the original failure if the wider check also fails,
     and avoid repeating datatype elaboration that may have defined names. *)
  fun typecheck_script_for_checked_driver solver script =
    let
      fun check dict_logic = typecheck_script_with_options
        {dict_logic = dict_logic, solver = SOME solver,
         elaborate_datatypes = true} script
      fun restricted_logic [] = false
        | restricted_logic (command :: rest) =
            case node_of command of
              CmdExit => false
            | CmdSetLogic name =>
                node_of name <> "ALL" orelse restricted_logic rest
            | _ => restricted_logic rest
    in
      (check NONE, NONE)
      handle primary as Feedback.HOL_ERR holerr =>
        if Feedback.top_structure_of holerr = "SmtLib_Datatypes" orelse
           not (restricted_logic script) then raise primary
        else
          ((check (SOME "ALL"), SOME holerr)
           handle Feedback.HOL_ERR _ => raise primary)
    end

  (* Build the exact selector interpretation installed by datatype
     elaboration for one TypeBase constructor field.  Parser clients that
     validate an already-installed datatype use this to distinguish
     same-typed selectors belonging to different constructors or positions. *)
  fun canonical_datatype_selector_case constructor field_index scrutinee =
    let
      val datatype_ty = Term.type_of scrutinee
      fun constructor_domains ty =
        case Lib.total Type.dom_rng ty of
          NONE => []
        | SOME (domain, range) =>
            domain :: constructor_domains range
      val constructors =
        List.map (TypeBasePure.cinst datatype_ty)
          (TypeBase.constructors_of datatype_ty)
        handle Feedback.HOL_ERR holerr =>
          raise ERR "canonical_datatype_selector_case"
            ("scrutinee has no TypeBase datatype mapping: " ^
             Feedback.message_of holerr)
      val target =
        case List.find (fn candidate =>
            Term.same_const candidate constructor) constructors of
          SOME candidate => candidate
        | NONE => raise ERR "canonical_datatype_selector_case"
            "constructor does not belong to the scrutinee datatype"
      val target_domains = constructor_domains (Term.type_of target)
      val result_ty =
        List.nth (target_domains, field_index)
        handle Subscript =>
          raise ERR "canonical_datatype_selector_case"
            "selector field index is outside the constructor"
      fun pattern candidate =
        let
          val domains = constructor_domains (Term.type_of candidate)
          val variables = Lib.mapi (fn index => fn domain =>
            Term.mk_var ("datatype_selector" ^ Int.toString index, domain))
            domains
        in
          (Term.list_mk_comb (candidate, variables), variables)
        end
      fun branch candidate =
        let val (lhs, variables) = pattern candidate in
          (lhs,
           if Term.same_const candidate target then
             List.nth (variables, field_index)
           else boolSyntax.mk_arb result_ty)
        end
    in
      TypeBase.mk_case (scrutinee, List.map branch constructors)
    end

in

  val loc_of = loc_of
  val node_of = node_of
  val parse_script_string = parse_script_string
  val parse_script_file = parse_script_file
  val install_datatype_elaborator = install_datatype_elaborator
  val default_typecheck_options = default_typecheck_options
  val typecheck_script_with_options = typecheck_script_with_options
  val typecheck_script_for_checked_driver = typecheck_script_for_checked_driver

  val smtlib_mk_let_bindings = smtlib_mk_let_bindings
  val smtlib_mk_let = smtlib_mk_let

  val parse_declare_fun = parse_declare_fun

  val parse_type = parse_type
  val parse_type_with_key = parse_type_with_key
  val parse_type_list = parse_type_list

  (* Apply a dictionary symbol when a client parser has already separated
     its indices and term arguments according to its own concrete syntax. *)
  val apply_term = t_with_term_args
  val canonical_datatype_selector_case =
    canonical_datatype_selector_case
  val unknown_symbol_diagnostic = unknown_symbol_diagnostic
  val unknown_symbol_origin = unknown_symbol_origin

  val parse_term_with_cfg = parse_term_with_cfg
  val parse_term = parse_term
  val parse_term_list = parse_term_list
  val parse_term_sourced_with_backend_and_indices =
    parse_term_sourced_with_backend_and_indices
  val apply_construction_symbol = apply_construction_symbol
  val parse_term_sourced_with_policy_and_indices =
    parse_term_sourced_with_policy_and_indices
  val construction_recipe_parsefn = construction_recipe_parsefn
  val construction_value_parsefn = construction_value_parsefn
  val make_proof_stream_tokenizer = make_proof_stream_tokenizer
  val cpc_recursive_binders = cpc_recursive_binders
  val cpc_recursive_named_binders = cpc_recursive_named_binders
  val make_cpc_proof_stream_tokenizer = make_cpc_proof_stream_tokenizer
  val make_cpc_proof_tokenizer_from_input =
    make_cpc_proof_tokenizer_from_input
  val make_proof_input_tokenizer = make_proof_input_tokenizer
  val proof_string_token = proof_string_token
  val proof_quoted_symbol_token = proof_quoted_symbol_token
  val proof_symbol_text = proof_symbol_text

  (* 'parse_file' parses an SMT-LIB 2 benchmark, returning the
     benchmark's logic, two dictionaries containing all types and
     terms, respectively, declared in the benchmark, and a list of
     "assert"ed formulae *)

  (* This parser handles a restricted subset of SMT-LIB 2.  Recognised
     commands: set-info and set-option (content discarded), set-logic,
     get-info, get-option, declare-sort, define-sort (content checked
     and discarded), declare-const, declare-fun, define-const,
     define-fun, assert, push, pop, reset, reset-assertions, check-sat,
     check-sat-assuming, get-proof, get-unsat-assumptions, get-unsat-core,
     get-model, get-value, get-assignment, get-assertions, echo, and exit.
     Solver query commands update parser state, but model/value/core output
     is not produced by this parser or by proof reconstruction mode.
     Recursive definition commands predeclare their recursive signatures and
     add their equations to the assertion context.  Datatype commands install
     uninterpreted datatype sorts plus constructor, selector, and tester symbols
     for bounded command-state checking.  Any other command is rejected with
     "unknown command". *)

  fun parse_file_state_with_options
      (options as {dict_logic, ...}: typecheck_options) (path : string)
      : command_state_snapshot =
  let
    (* parse the file contents *)
    val _ = if Library.trace() > 1 then
        Feedback.HOL_MESG
          ("HolSmtLib: parsing SMT-LIB 2 benchmark file '" ^ path ^ "'" ^
           (case dict_logic of
              NONE => ""
            | SOME logic => " with " ^ logic ^ " dictionaries"))
      else ()
  in
    typecheck_script_with_options options (parse_script_file path)
  end

  (* Treat only typechecked higher-order application as cvc5's @. Preserve
     indexed identifiers and all other bytes of the input script. *)
  fun normalize_cvc5_apply path expected_logic =
    let
      val text = Portable.bracket (fn () => TextIO.openIn path)
        TextIO.closeIn TextIO.inputAll
      val positions = ref (Redblackset.empty Int.compare)
      fun record loc =
        positions := Redblackset.add (!positions, #offset (span_start loc))
      val state = typecheck_script_recording_apply record
        {dict_logic = NONE, solver = SOME "cvc5", elaborate_datatypes = false}
        (parse_script_string text)
      val logic = #logic state
      val _ =
        if logic = expected_logic then ()
        else raise ERR "normalize_cvc5_apply"
          ("set-logic " ^ logic ^ " does not match " ^ expected_logic)
      val _ =
        case SmtLib_Logics.fragment_violation_diagnostic logic
          (#surface_flags state) (query_fragment_terms (#queries state)) of
          NONE => ()
        | SOME diagnostic => raise ERR "normalize_cvc5_apply" diagnostic
      val next = make_located_tokenizer text
      fun offset tok = #offset (span_start (token_loc tok))
      fun rewrite [] start pieces =
            String.concat (List.rev (String.extract (text, start, NONE) ::
              pieces))
        | rewrite (pos :: rest) start pieces =
            case next () of
              SOME tok =>
                if offset tok = pos then
                  (case next () of
                     SOME (marker as Token {text = "_", kind = AtomToken, ...}) =>
                       let
                         val stop = offset marker
                         val chunk = String.substring (text, start, stop - start)
                       in rewrite rest (stop + 1) ("@" :: chunk :: pieces) end
                   | _ => raise ERR "normalize_cvc5_apply"
                       "application position has no underscore")
                else rewrite (pos :: rest) start pieces
            | NONE => raise ERR "normalize_cvc5_apply"
                "application position is outside the input"
    in
      case Redblackset.listItems (!positions) of
        [] => NONE
      | offsets => SOME (rewrite offsets 0 [])
    end

  fun parse_file_state (path : string) : command_state_snapshot =
    parse_file_state_with_options default_typecheck_options path

  fun parse_file (path : string)
      : string * Type.hol_type dict * Term.term dict * Term.term list =
    legacy_result_of_state (parse_file_state path)

end  (* local *)

end
