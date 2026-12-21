(* Copyright (c) 2009-2011 Tjark Weber. All rights reserved. *)

(* Proof reconstruction for Z3: parsing of Z3's proofs *)

structure Z3_ProofParser =
struct

  (* I tried to implement this parser in ML-Lex/ML-Yacc, but gave up
     on that -- mainly for two reasons: 1. The whole toolchain/build
     process gets more complicated. 2. Performance and memory usage of
     the generated parser were far from satisfactory (probably because
     my naive definition of the underlying grammar required the parser
     to maintain a large stack internally). *)

local

  local open HolSmtTheory smtstringz3Theory in end

  open Z3_Proof

  val ERR = Feedback.mk_HOL_ERR "Z3_ProofParser"
  val WARNING = Feedback.HOL_WARNING "Z3_ProofParser"

  (* Z3 numeral and bit-vector literal tokens. *)
  structure Literals =
  struct
    fun numeric token =
        let
          fun digits text = String.size text > 0 andalso
            List.all Char.isDigit (String.explode text)
          fun signed_integer text =
            if String.isPrefix "-" text then
              digits (String.extract (text, 1, NONE))
            else digits text
          val fields = String.fields (Lib.equal #"/") token
          val fraction =
            case fields of
              [numerator, denominator] =>
                signed_integer numerator andalso digits denominator
            | _ => false
          val negated = String.isPrefix "-" token andalso
            signed_integer token
        in
          if negated orelse fraction then
            let
              (* convert to a fraction, if it isn't already *)
              val n_fraction =
                if fraction then
                  token
                else
                  token ^ "/1"
              val (left, right) = Lib.pair_of_list
                (String.fields (Lib.equal #"/") n_fraction)
              val numerator = Arbint.fromString left
              val denominator = Arbint.fromString right
            in
              if denominator = Arbint.one then
                realSyntax.term_of_int numerator
              else
                realSyntax.mk_div (realSyntax.term_of_int numerator,
                  realSyntax.term_of_int denominator)
            end
          else
            SmtLib_Theories.decline "<z3_builtin_dict._>"
              "not a negated numeral or fraction"
        end

    fun word token =
        if String.size token > 2 andalso String.isPrefix "bv" token andalso
           Char.isDigit (String.sub (token, 2)) andalso
           String.isSubstring "[" token then
          let
            val args = String.extract (token, 2, NONE)
            val (value, args) =
              Lib.pair_of_list (String.fields (Lib.equal #"[") args)
            val (size, args) = Lib.pair_of_list (String.fields (Lib.equal #"]")
              args)
            val _ = args = "" orelse
              SmtLib_Theories.decline "<z3_builtin_dict._>"
                "not a bit-vector constant"
            val value = Library.parse_arbnum value
            val size = Library.parse_arbnum size
          in
            wordsSyntax.mk_word (value, size)
          end
        else
          SmtLib_Theories.decline "<z3_builtin_dict._>"
            "not a bit-vector constant"

  end

  (* Proof-local constructors over bounded schematic operands. *)
  structure Constructors =
  struct
    type callback = string -> Term.term list -> Term.term list -> Term.term
    val equality : callback = SmtLib_Theories.chainable
      (SmtLib_Theories.same_type_binary SmtRegLanProve.proof_equality)
    val entries : (string * callback) list =
      [("iff", SmtLib_Theories.K_zero_two boolSyntax.mk_eq),
       ("implies", SmtLib_Theories.K_zero_two boolSyntax.mk_imp),
       ("~", SmtLib_Theories.K_zero_two boolSyntax.mk_eq),
       ("~", SmtLib_Theories.K_zero_one
         (SmtLib_Theories.typed_unary intSyntax.int_ty intSyntax.mk_negated)),
       ("~", SmtLib_Theories.K_zero_one
         (SmtLib_Theories.typed_unary realSyntax.real_ty
           realSyntax.mk_negated)),
       ("mkbv", SmtLib_Theories.K_zero_list (fn values =>
         bitstringSyntax.mk_v2w
           (listSyntax.mk_list (List.rev values, Type.bool),
            fcpSyntax.mk_int_numeric_type (List.length values))))]
  end

  (* Type/index-only Z3 FP constructors. *)
  structure FpConstructors =
  struct
    fun z3_is_smtfp_type ty =
      let val {Thy, Tyop, ...} = Type.dest_thy_type ty
      in Thy = "smtfloat" andalso Tyop = "smtfp" end
      handle Feedback.HOL_ERR _ => false

    fun z3_is_rounding_type ty =
      Type.compare (ty, SmtLib_Theories.rounding_mode_ty) = EQUAL

    fun z3_expect_word_width name width tm =
      let
        val actual = fcpLib.index_to_num (wordsSyntax.dim_of tm)
      in
        if actual = Arbnum.fromInt width then ()
        else SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          (Int.toString width ^ "-bit bit-vector expected")
      end
      handle Feedback.HOL_ERR _ =>
        SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          (Int.toString width ^ "-bit bit-vector expected")

    fun z3_smtfp_packed_type x =
      let
        val {Thy, Tyop, Args, ...} =
          Type.dest_thy_type (Term.type_of x)
        val _ = Thy = "smtfloat" andalso Tyop = "smtfp" orelse
          SmtLib_Theories.decline "<z3_builtin_dict.bv_wrap>"
            "FloatingPoint or RoundingMode operand expected"
        val (significand_index, exponent_index) = Lib.pair_of_list Args
        val significand_width = fcpLib.index_to_num significand_index
        val exponent_width = fcpLib.index_to_num exponent_index
        val packed_width = Arbnum.plus1
          (Arbnum.+ (significand_width, exponent_width))
      in
        wordsSyntax.mk_word_type (fcpLib.index_type packed_width)
      end

    fun z3_positive_word_index name width =
      let
        fun invalid () =
          SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
            (name ^ ": positive numeric bit-vector width index expected")
      in
        ((let val value = SmtLib_Theories.natural_of_index width in
            if Arbnum.compare (value, Arbnum.zero) = GREATER then
              fcpLib.index_type value
            else invalid ()
          end)
         handle Interrupt => raise Interrupt
              | _ => invalid ())
      end

    fun z3_bv_wrap x =
      if z3_is_smtfp_type (Term.type_of x) then
        SmtLib_Theories.smtfloat_app_result "smtfp_pack_bv"
          (z3_smtfp_packed_type x) [x]
      else if z3_is_rounding_type (Term.type_of x) then
        SmtLib_Theories.smtfloat_app "smtfp_pack_rounding" [x]
      else
        SmtLib_Theories.decline "<z3_builtin_dict.bv_wrap>"
          "FloatingPoint or RoundingMode operand expected"

    fun z3_bv2rm name bits =
      let val _ = z3_expect_word_width name 3 bits in
        SmtLib_Theories.smtfloat_app "smtfp_unpack_rounding" [bits]
      end

    fun z3_fp_binary name hol_name (x, y) =
      if z3_is_smtfp_type (Term.type_of x) andalso
         Type.compare (Term.type_of x, Term.type_of y) = EQUAL then
        SmtLib_Theories.smtfloat_app hol_name [x, y]
      else
        SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          "equal FloatingPoint operand sorts expected"

    fun z3_fp_to_bv_i name hol_name indices args =
      case (indices, args) of
        ([width], [mode, x]) =>
          if z3_is_rounding_type (Term.type_of mode) andalso
             z3_is_smtfp_type (Term.type_of x) then
            SmtLib_Theories.smtfloat_app_result hol_name
              (wordsSyntax.mk_word_type
                (z3_positive_word_index name width)) [mode, x]
          else
            SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
              "RoundingMode and FloatingPoint operands expected"
      | ([_], _) => SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          "two arguments expected"
      | _ => SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          "one bit-vector width index expected"

    fun z3_fp_to_real_i x =
      if z3_is_smtfp_type (Term.type_of x) then
        SmtLib_Theories.smtfloat_app "smtfp_to_real" [x]
      else
        SmtLib_Theories.decline "<z3_builtin_dict.fp.to_real_I>"
          "FloatingPoint operand expected"

    val z3_hi_fp_unspecified_diagnostic =
      "Z3_FPA2BV_HI_FP_UNSPECIFIED_UNSUPPORTED"

    fun z3_hi_fp_unspecified _ _ _ =
      (* Z3 4.11.2 source evidence: [hi_fp_unspecified] occurs only as the
         Boolean fpa2bv/fpa rewriter parameter in [*_rewriter_params.pyg] and
         is never declared by [fpa_decl_plugin] as an AST term.  The proof
         inventory for pinned Z3 4.11.2, 4.12.4, 4.13.0, 4.14.1 and 4.15.3 --
         all in-tree proof fixtures plus the HOLSMT_VALIDATION_DIR corpus --
         contains zero occurrences of the token as a proof term.  It therefore
         has no term type or HOL denotation to reconstruct.  Keep the exact
         token enumerated so it cannot fall through to the proof catch-all. *)
      SmtLib_Theories.decline "<z3_builtin_dict.hi_fp_unspecified>"
        (z3_hi_fp_unspecified_diagnostic ^
         ": Z3 configuration parameter is not a proof term")

    type callback = string -> Term.term list -> Term.term list -> Term.term
    val entries : (string * callback) list =
      [("bv_wrap", SmtLib_Theories.K_zero_one z3_bv_wrap),
       ("rm", SmtLib_Theories.K_zero_one (z3_bv2rm "rm")),
       ("bv2rm", SmtLib_Theories.K_zero_one (z3_bv2rm "bv2rm")),
       ("fp.min_i", SmtLib_Theories.K_zero_two
         (z3_fp_binary "fp.min_i" "smtfp_min")),
       ("fp.max_i", SmtLib_Theories.K_zero_two
         (z3_fp_binary "fp.max_i" "smtfp_max")),
       ("fp.to_ubv_I", fn _ => z3_fp_to_bv_i "fp.to_ubv_I" "smtfp_to_ubv"),
       ("fp.to_sbv_I", fn _ => z3_fp_to_bv_i "fp.to_sbv_I" "smtfp_to_sbv"),
       ("fp.to_real_I", SmtLib_Theories.K_zero_one z3_fp_to_real_i),
       ("hi_fp_unspecified", z3_hi_fp_unspecified)]

  end

  (***************************************************************************)
  (* auxiliary functions                                                     *)
  (***************************************************************************)

  fun proofterm_id (name : string) : int =
    if String.isPrefix "@x" name then
      let
        val id = Option.valOf (Int.fromString (String.extract (name, 2, NONE)))
          handle Option.Option =>
            raise ERR "proofterm_id" "'@x' not followed by an integer"
      in
        if id < 1 then
          raise ERR "proofterm_id" "integer less than 1 found"
        else
          id
      end
    else
      raise ERR "proofterm_id" "'@x' prefix expected"

  (***************************************************************************)
  (* parsing Z3 proofterms as terms                                          *)
  (***************************************************************************)

  (* Z3 proofterms are essentially encoded in SMT-LIB term syntax, so
     we re-use the SMT-LIB parser. *)

  (* LegacyDecimal limitation: the Z3 proof format does not syntactically
     separate a rule's
     premise proofterms from its final conclusion term.  The parser therefore
     parses proofterms and conclusion terms through one SMT-LIB term grammar,
     encoding proofterms as HOL terms of type :'pt.  If a conclusion term uses
     an identifier that is also a Z3 rule name, the term may be parsed as a
     proofterm-shaped term before replay can tell that it was the conclusion.

     A format-level fix would make premises an explicit list, e.g. by
     parenthesizing the premises before the conclusion.  That is an upstream
     Z3 change; the legacy HOL-term encoding cannot remove the ambiguity on
     its own. *)

  val pt_ty = Type.mk_vartype "'pt"
  val th_lemma_metadata_ty = listSyntax.mk_list_type stringSyntax.string_ty

  fun zero_prems name =
    SmtLib_Theories.K_zero_one (Lib.curry Term.mk_comb (Term.mk_var
      (name, Type.--> (Type.bool, pt_ty))))

  fun one_prem name =
    SmtLib_Theories.K_zero_two (Lib.uncurry (Lib.curry Term.mk_comb o
      Lib.curry Term.mk_comb (Term.mk_var (name, boolSyntax.list_mk_fun
      ([pt_ty, Type.bool], pt_ty)))))

  fun two_prems name =
  let
    val t = Term.mk_var (name,
      boolSyntax.list_mk_fun ([pt_ty, pt_ty, Type.bool], pt_ty))
  in
    SmtLib_Theories.K_zero_three (fn (p1, p2, concl) =>
      Term.list_mk_comb (t, [p1, p2, concl]))
  end

  fun list_prems name =
    SmtLib_Theories.K_zero_list (Lib.uncurry (Lib.curry Term.mk_comb o
      (Lib.curry Term.mk_comb (Term.mk_var (name, boolSyntax.list_mk_fun
      ([listSyntax.mk_list_type pt_ty, Type.bool], pt_ty))))) o
      Lib.apfst (Lib.C (Lib.curry listSyntax.mk_list) pt_ty) o Lib.front_last)

  fun th_lemma_normalize_index_string s =
  let
    val n = String.size s
    fun all_digits_until limit i =
      i >= limit orelse
      (Char.isDigit (String.sub (s, i)) andalso
       all_digits_until limit (i + 1))
    val int_suffix =
      n > 1 andalso String.sub (s, n - 1) = #"i" andalso
      (all_digits_until (n - 1) 0 orelse
       (n > 2 andalso
        (String.sub (s, 0) = #"-" orelse String.sub (s, 0) = #"~") andalso
        all_digits_until (n - 1) 1))
  in
    if int_suffix then String.substring (s, 0, n - 1) else s
  end

  fun th_lemma_index_to_string tm =
    th_lemma_normalize_index_string (Arbint.toString (intSyntax.int_of_term tm))
    handle Feedback.HOL_ERR _ =>
      th_lemma_normalize_index_string (Lib.fst (Term.dest_var tm))
      handle Feedback.HOL_ERR _ =>
        th_lemma_normalize_index_string (Library.term_to_string tm)

  fun th_lemma_metadata_of_index_terms indices =
    case List.map th_lemma_index_to_string indices of
      theory :: subkind :: rest =>
        mk_th_lemma_metadata (theory, SOME subkind, rest)
    | theory :: [] =>
        mk_th_lemma_metadata (theory, NONE, [])
    | [] =>
        raise ERR "th_lemma_metadata_of_index_terms"
          "th-lemma rule has no theory index"

  fun th_lemma_metadata_term ({theory, subkind, indices}
      : th_lemma_metadata) =
    listSyntax.mk_list
      (List.map stringSyntax.fromMLstring
        (theory :: Option.getOpt (subkind, "") :: indices),
       stringSyntax.string_ty)

  fun th_lemma_prems name metadata prems =
  let
    val (pts, concl) = Lib.front_last prems
    val t = Term.mk_var (name, boolSyntax.list_mk_fun
      ([th_lemma_metadata_ty, listSyntax.mk_list_type pt_ty, Type.bool], pt_ty))
  in
    Term.list_mk_comb (t, [th_lemma_metadata_term metadata,
      listSyntax.mk_list (pts, pt_ty), concl])
  end

  fun list_args_zero_prems name =
    SmtLib_Theories.K_list_one (fn indices => fn term =>
      let
        val arg_types = List.map Term.type_of indices
        val fn_type = arg_types @ [Type.bool]
        val t = Term.mk_var (name, boolSyntax.list_mk_fun (fn_type, pt_ty))
        val args = indices @ [term]
      in
        Term.list_mk_comb (t, args)
      end)

  (* This function is used only to allow some symbols used as indices in indexed
     identifiers to be parsed (as terms) without the parser erroring out due to
     not having the symbols in the term dictionary. *)
  fun builtin_name name =
    SmtLib_Theories.K_zero_zero (Term.mk_var (name, Type.alpha))

  fun z3_leftassoc name make args =
    case args of
      first :: second :: rest =>
        List.foldl (fn (next, result) => make (result, next))
          (make (first, second)) rest
    | _ => SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
        "at least two arguments expected"

  (***************************************************************************)
  (* Z3-internal Unicode-string symbols                                      *)
  (***************************************************************************)

  val z3_string_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "smtstr", Args = []}
  val z3_char_width = Arbnum.fromInt 18
  val z3_char_index_ty = fcpLib.index_type z3_char_width
  val z3_char_ty = wordsSyntax.mk_word_type z3_char_index_ty
  val z3_char_result_terms = ThreadCell.new (fn () => ([] : Term.term list))

  fun is_z3_char c =
    (case Lib.total boolSyntax.dest_cond c of
       SOME (_, then_tm, else_tm) =>
         is_z3_char then_tm andalso is_z3_char else_tm
     | NONE =>
         (case Lib.total boolSyntax.strip_comb c of
            SOME (head, _) =>
              List.exists (Term.aconv head) (!(z3_char_result_terms ()))
          | NONE => false))

  fun z3_char_to_num c = wordsSyntax.mk_w2n c

  fun z3_char_to_int c =
    if Type.compare (Term.type_of c, z3_char_ty) = EQUAL then
      Term.mk_comb (intSyntax.int_injection, z3_char_to_num c)
    else
      SmtLib_Theories.decline "<z3_string_dict.char.to_int>"
        "expected one Char argument"

  fun z3_num_to_char n =
    wordsSyntax.mk_n2w (n, z3_char_index_ty)

  fun z3_string_const name =
    Term.prim_mk_const {Thy = "smtstringz3", Name = name}

  fun z3_string_app name args =
    Term.list_mk_comb (z3_string_const name, args)

  fun smtstring_app name args =
    Term.list_mk_comb
      (Term.prim_mk_const {Thy = "smtstring", Name = name}, args)

  fun apply_native_const const args =
    let
      fun apply_one (arg, rator) =
        let
          val (domain, _) = Type.dom_rng (Term.type_of rator)
        in
          Term.mk_comb (Term.inst
            (Type.match_type domain (Term.type_of arg)) rator, arg)
        end
    in
      List.foldl apply_one const args
    end

  fun holsmt_app name args =
    apply_native_const
      (Term.prim_mk_const {Thy = "HolSmt", Name = name}) args

  fun rich_list_app name args =
    apply_native_const
      (Term.prim_mk_const {Thy = "rich_list", Name = name}) args

  fun is_z3_string tm = Type.compare (Term.type_of tm, z3_string_ty) = EQUAL

  fun z3_result_type ty =
    case Lib.total Type.dom_rng ty of
      SOME (_, range) => z3_result_type range
    | NONE => ty

  (* The same HolSmt constants SmtLib_Theories reads seq.extract and
     seq.at as, so a goal's own term and Z3's echo of it agree. *)
  fun seq_extract (s, i, n) =
    if is_z3_string s then smtstring_app "smtstr_substr" [s, i, n]
    else holsmt_app "smt_seq_extract" [s, i, n]

  fun seq_at (s, i) =
    if is_z3_string s then smtstring_app "smtstr_at" [s, i]
    else holsmt_app "smt_seq_at" [s, i]

  fun z3_natural tm =
    numSyntax.mk_numeral (Arbint.toNat (intSyntax.int_of_term tm))

  fun z3_seq_unit_inv s =
    if is_z3_string s then
      z3_num_to_char (z3_string_app "seq_unit_inv" [s])
    else
      holsmt_app "smt_seq_nth" [s, intSyntax.zero_tm]

  fun z3_seq_pre (s, i) =
    if is_z3_string s then
      let
        val length = smtstring_app "smtstr_len" [s]
        val invalid = boolSyntax.mk_disj
          (intSyntax.mk_less (i, intSyntax.zero_tm),
           intSyntax.mk_less (length, i))
      in
        boolSyntax.mk_cond (invalid, s,
          smtstring_app "smtstr_substr" [s, intSyntax.zero_tm, i])
      end
    else
      let
        val index = intSyntax.mk_Num i
        val invalid = boolSyntax.mk_disj
          (intSyntax.mk_less (i, intSyntax.zero_tm),
           numSyntax.mk_less (listSyntax.mk_length s, index))
      in
        boolSyntax.mk_cond (invalid, s, listSyntax.mk_take (index, s))
      end

  fun z3_seq_post (s, i) =
    if is_z3_string s then
      let val length = smtstring_app "smtstr_len" [s] in
        boolSyntax.mk_cond (intSyntax.mk_leq (i, intSyntax.zero_tm), s,
          smtstring_app "smtstr_substr" [s, i, length])
      end
    else
      boolSyntax.mk_cond (intSyntax.mk_leq (i, intSyntax.zero_tm), s,
        listSyntax.mk_drop (intSyntax.mk_Num i, s))

  fun z3_same_index expected actual =
    Term.same_const expected actual orelse Term.aconv expected actual

  fun z3_indexed_unary name make =
    let val marker = z3_string_const name
    in
      fn _ => fn indices => fn args =>
        case (indices, args) of
          ([], []) => marker
        | ([], [x]) => make x
        | ([index], [x]) =>
            if z3_same_index marker index then make x
            else SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
        | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
            "at most one self index and one argument expected"
    end

  fun z3_indexed_binary name make =
    let val marker = z3_string_const name
    in
      fn _ => fn indices => fn args =>
        case (indices, args) of
          ([], []) => marker
        | ([], [x, y]) => make (x, y)
        | ([index], [x, y]) =>
            if z3_same_index marker index then make (x, y)
            else SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
        | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
            "at most one self index and two arguments expected"
    end

  fun z3_indexed_unary_marker name make =
    let val marker = Term.mk_var (name, Type.alpha)
    in
      fn _ => fn indices => fn args =>
        case (indices, args) of
          ([], []) => marker
        | ([index], [x]) =>
            if Term.is_var index andalso
               Lib.fst (Term.dest_var index) = name then make x
            else SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
        | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
            "one self index and one argument expected"
    end

  fun z3_indexed_binary_marker name make =
    let val marker = Term.mk_var (name, Type.alpha)
    in
      fn _ => fn indices => fn args =>
        case (indices, args) of
          ([], []) => marker
        | ([], [x, y]) => make (x, y)
        | ([index], [x, y]) =>
            if z3_same_index marker index then make (x, y)
            else SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
        | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
          "at most one self index and two arguments expected"
    end

  fun z3_string_witness_specs version =
    let
      val common =
        ["seq.prefix.c", "seq.prefix.d", "seq.prefix.x",
         "seq.prefix.y", "seq.prefix.z",
         "str.<.c", "str.<.d", "str.<.x", "str.<.y", "str.<.z"]
      val names =
        case version of
          "4.11.2" => common
        | "4.12.4" => common @ ["seq.p.suffix"]
        | "4.13.0" => common @ ["seq.p.suffix"]
        | "4.14.1" => common @ ["seq.p.suffix"]
        | "4.15.3" => common @ ["seq.p.suffix"]
        | _ => raise ERR "z3_string_witness_specs"
            ("no pinned string-proof inventory for Z3 " ^ version)
      fun result_ty name =
        if String.isSuffix ".c" name orelse String.isSuffix ".d" name then
          z3_char_ty
        else z3_string_ty
      fun witness name =
        let
          val ty = boolSyntax.list_mk_fun
            ([z3_string_ty, z3_string_ty], result_ty name)
        in
          (name, Term.mk_var (name, ty))
        end
    in
      List.map witness names
    end

  fun z3_string_witness_entry (name, witness) =
    (name, fn _ => fn indices => fn args =>
      case (indices, args) of
        ([], []) => witness
      | ([index], [x, y]) =>
          if Term.aconv index witness then
            Term.list_mk_comb (witness, [x, y])
          else
            SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
      | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
          "one self index and two arguments expected")

  fun z3_bits2char bits =
    let
      val zero = wordsSyntax.mk_word (Arbnum.zero, z3_char_width)
      fun add_bit ([], 18, sum) = sum
        | add_bit (bit :: rest, index, sum) =
            let
              val weight = wordsSyntax.mk_word
                (Arbnum.pow (Arbnum.two, Arbnum.fromInt index),
                 z3_char_width)
              val contribution =
                boolSyntax.mk_cond (bit, weight, zero)
            in
              add_bit (rest, index + 1,
                wordsSyntax.mk_word_or (sum, contribution))
            end
        | add_bit _ = SmtLib_Theories.decline "<z3_string_dict.bits2char>"
            "exactly 18 Boolean arguments expected"
    in
      add_bit (bits, 0, zero)
    end

  (* Z3 treats String as (Seq Char), but `Char` and `(_ BitVec 18)` have
     the same HOL representation.  The parser preserves the lexical Char
     spelling long enough to select the separate `Seq Char` dictionary entry. *)
  fun z3_sequence_ty element = SmtLib_Theories.sequence_ty element

  val z3_string_seq_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "smtstr", Args = []}

  (* The legacy Z3 proof grammar represents the sort annotation in
     `(as seq.empty (Seq Int))` as a term-shaped index.  These markers are
     consumed only by the proof-local `seq.empty` entry below; they preserve
     the element type without admitting a term-level Seq sort. *)
  val z3_int_sort_marker = intSyntax.zero_tm
  val z3_char_sort_marker = z3_num_to_char numSyntax.zero_tm

  fun z3_seq_sort_marker element =
    if Term.aconv element z3_char_sort_marker then z3_char_sort_marker
    else listSyntax.mk_nil (Term.type_of element)

  fun z3_seq_type_marker element =
    Term.mk_var ("z3_seq_type_marker", element)

  fun z3_seq_empty marker =
    if Term.aconv marker z3_char_sort_marker then
      SmtLib_String_Literal.mk_string_term ""
    else
      case Lib.total listSyntax.dest_list_type (Term.type_of marker) of
        SOME element => listSyntax.mk_nil element
      | NONE => SmtLib_Theories.decline "<z3_string_dict.seq.empty>"
          "expected a Seq sort marker"

  val z3_empty_marker = listSyntax.mk_nil intSyntax.int_ty

  fun z3_as_seq_empty (empty, marker) =
    if Term.aconv empty z3_empty_marker then z3_seq_empty marker
    else SmtLib_Theories.decline "<z3_string_dict.as>" "not a seq.empty annotation"

  fun z3_char_type _ indices args =
    if List.null indices andalso List.null args then
      z3_char_ty
    else SmtLib_Theories.decline "<z3_string_tydict.Char>" "no arguments expected"

  val z3_string_tydict = Library.dict_from_list [
    ("String", SmtLib_Theories.K_zero_zero z3_string_ty),
    ("Char", z3_char_type),
    ("Seq", SmtLib_Theories.K_zero_one z3_sequence_ty),
    ("Seq Char", SmtLib_Theories.K_zero_one (fn _ => z3_string_seq_ty))
  ]

  fun z3_string_tmdict version =
    let
      val string_witnesses = z3_string_witness_specs version
      val entries = [
        ("_", SmtLib_Theories.zero_zero (fn token =>
          case SmtLib_Parser.proof_string_token token of
            SOME value =>
              (SmtLib_String_Literal.mk_string_term value
               handle SmtLib_String_Literal.InvalidStringLiteral detail =>
                 SmtLib_Theories.decline "<z3_string_dict._>" detail)
          | NONE => SmtLib_Theories.decline "<z3_string_dict._>"
              "not a proof string literal")),
        ("re.diff", SmtLib_Theories.K_zero_two (fn (x, y) =>
          if Library.same_const
              (Term.prim_mk_const
                {Thy = "smtstring", Name = "reglan_all"}) x then
            (* Z3 canonicalizes re.diff re.all R to re.comp R in proofs.
               Keep that proof-local alias canonical without changing the
               ordinary SMT-LIB surface dictionary. *)
            Term.list_mk_comb
              (Term.prim_mk_const
                {Thy = "smtstring", Name = "reglan_comp"}, [y])
          else
            Term.list_mk_comb
              (Term.prim_mk_const
                {Thy = "smtstring", Name = "reglan_diff"}, [x, y]))),
        ("Char", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([code], []) => z3_num_to_char (z3_natural code)
          | ([], []) => z3_char_sort_marker
          | _ => SmtLib_Theories.decline "<z3_string_dict.Char>"
              "one code-point index or a sort marker expected"),
        ("Int", SmtLib_Theories.K_zero_zero z3_int_sort_marker),
        ("Seq", SmtLib_Theories.K_zero_one z3_seq_sort_marker),
        ("seq.empty", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([], []) => z3_empty_marker
          | ([marker], []) => z3_seq_empty marker
          | ([], [marker]) => z3_seq_empty marker
          | _ => SmtLib_Theories.decline "<z3_string_dict.seq.empty>"
              "one Seq sort annotation and no arguments expected"),
        ("as", SmtLib_Theories.K_zero_two z3_as_seq_empty),
        (* These aliases keep Z3's public (Seq Char) surface on the same
           smtstr carrier as String, rather than falling through to the
           generic list builders. *)
        ("seq.++", SmtLib_Theories.K_zero_two
          (fn (s, t) => if is_z3_string s then
             smtstring_app "smtstr_concat" [s, t]
           else listSyntax.mk_append (s, t))),
        ("seq.len", SmtLib_Theories.K_zero_one
          (fn s => if is_z3_string s then smtstring_app "smtstr_len" [s]
                   else Term.mk_comb
                     (intSyntax.int_injection, listSyntax.mk_length s))),
        ("seq.extract", SmtLib_Theories.K_zero_three seq_extract),
        ("seq.at", SmtLib_Theories.K_zero_two seq_at),
        ("seq.nth", SmtLib_Theories.K_zero_two
          (fn (s, i) => if is_z3_string s then z3_num_to_char
             (z3_string_app "seq_nth_i" [s, intSyntax.mk_Num i])
           else holsmt_app "smt_seq_nth" [s, i])),
        ("seq.contains", SmtLib_Theories.K_zero_two
          (fn (s, t) => if is_z3_string s then
             smtstring_app "smtstr_contains" [s, t]
           else rich_list_app "IS_SUBLIST" [s, t])),
        ("seq.indexof", SmtLib_Theories.K_zero_three
          (fn (s, t, i) => if is_z3_string s then
             smtstring_app "smtstr_indexof" [s, t, i]
           else holsmt_app "smt_seq_indexof" [s, t, i])),
        ("seq.replace", SmtLib_Theories.K_zero_three
          (fn (s, t, u) => if is_z3_string s then
             smtstring_app "smtstr_replace" [s, t, u]
           else holsmt_app "smt_seq_replace" [s, t, u])),
        ("seq.prefixof", SmtLib_Theories.K_zero_two
          (fn (s, t) => if is_z3_string s then
             smtstring_app "smtstr_prefixof" [s, t]
           else listSyntax.mk_isprefix (s, t))),
        ("seq.suffixof", SmtLib_Theories.K_zero_two
          (fn (s, t) => if is_z3_string s then
             smtstring_app "smtstr_suffixof" [s, t]
           else rich_list_app "IS_SUFFIX" [t, s])),
        ("seq.unit", SmtLib_Theories.K_zero_one
          (fn c => if Type.compare (Term.type_of c, z3_char_ty) = EQUAL
                      orelse is_z3_char c then
             z3_string_app "seq_unit" [z3_char_to_num c]
           else listSyntax.mk_cons
             (c, listSyntax.mk_nil (Term.type_of c)))),
        ("seq.unit-inv", z3_indexed_unary_marker "seq.unit-inv"
          z3_seq_unit_inv),
        (* Z3 exposes these internal helpers in Seq proof certificates.  They
           have String-specific meanings only on the smtstr carrier; for a
           genuine Seq A certificate, reconstruct their native list forms.
           The nth_i/tail uses are guarded by Z3's in-range branch, while
           nth_u is deliberately the existing totalized Seq access. *)
        ("seq.nth_i", SmtLib_Theories.K_zero_two
          (fn (s, i) => if is_z3_string s then z3_num_to_char
             (z3_string_app "seq_nth_i" [s, intSyntax.mk_Num i])
           else listSyntax.mk_el (intSyntax.mk_Num i, s))),
        ("seq.nth_u", SmtLib_Theories.K_zero_two
          (fn (s, i) => if is_z3_string s then z3_num_to_char
             (z3_string_app "seq_nth_i" [s, intSyntax.mk_Num i])
           else holsmt_app "smt_seq_nth" [s, i])),
        ("seq.pre", z3_indexed_binary_marker "seq_pre" z3_seq_pre),
        ("seq.post", z3_indexed_binary_marker "seq_post" z3_seq_post),
        ("seq.tail", z3_indexed_binary "seq_tail"
          (fn (s, i) => if is_z3_string s then z3_string_app "seq_tail"
             [s, intSyntax.mk_Num i]
           else listSyntax.mk_drop
             (numSyntax.mk_plus (intSyntax.mk_Num i,
               numSyntax.mk_numeral Arbnum.one), s))),
        ("seq.eq",  z3_indexed_binary "seq_eq"
          (fn (s, t) => if is_z3_string s then z3_string_app "seq_eq" [s, t]
           else boolSyntax.mk_eq (s, t))),
        ("seq.stoi", z3_indexed_binary "seq_stoi"
          (fn (s, i) => z3_string_app "seq_stoi"
            [s, z3_natural i])),
        ("seq.digit2int", z3_indexed_unary "seq_digit2int"
          (fn c => z3_string_app "seq_digit2int"
            [z3_char_to_num c])),
        ("seq.digit", SmtLib_Theories.K_zero_one
          (fn c => z3_string_app "seq_digit" [z3_char_to_num c])),
        ("char.is_digit", SmtLib_Theories.K_zero_one
          (fn c => z3_string_app "char_is_digit"
            [z3_char_to_num c])),
        ("char.to_int", SmtLib_Theories.K_zero_one z3_char_to_int),
        ("char.<=", SmtLib_Theories.K_zero_two
          (fn (c, d) => numSyntax.mk_leq
            (z3_char_to_num c, z3_char_to_num d))),
        ("bits2char", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([], []) => Term.mk_var ("bits2char", Type.alpha)
          | ([marker], bits) =>
              if Term.is_var marker andalso
                 Lib.fst (Term.dest_var marker) = "bits2char" then
                z3_bits2char bits
              else
                SmtLib_Theories.decline "<z3_string_dict.bits2char>"
                  "unexpected self index"
          | _ => SmtLib_Theories.decline "<z3_string_dict.bits2char>"
              "one self index and 18 arguments expected"),
        ("char.bit", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([marker, bit], [c]) =>
              if Term.is_var marker andalso
                 Lib.fst (Term.dest_var marker) = "char.bit" then
                z3_string_app "char_bit"
                  [z3_natural bit, z3_char_to_num c]
              else
                SmtLib_Theories.decline "<z3_string_dict.char.bit>"
                  "unexpected self index"
          | ([], []) => Term.mk_var ("char.bit", Type.alpha)
          | _ => SmtLib_Theories.decline "<z3_string_dict.char.bit>"
              "self index, bit index, and one argument expected"),
        ("aut.accept", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([marker], [s, state, re]) =>
              if Term.is_var marker andalso
                 Lib.fst (Term.dest_var marker) = "aut.accept" then
                z3_string_app "aut_accept"
                  [s, z3_natural state, re]
              else
                SmtLib_Theories.decline "<z3_string_dict.aut.accept>"
                  "unexpected self index"
          | ([], []) => Term.mk_var ("aut.accept", Type.alpha)
          | _ => SmtLib_Theories.decline "<z3_string_dict.aut.accept>"
              "one self index and three arguments expected")
      ]
    in
      Library.dict_from_list
        (entries @ List.map z3_string_witness_entry string_witnesses)
    end

  fun proof_rule_builtin (rule : proof_rule) =
    let
      val names = rule_names rule
      fun builtin name =
        case #premise_shape rule of
          ZeroPremises => SOME (name, zero_prems name)
        | OnePremise => SOME (name, one_prem name)
        | TwoPremises => SOME (name, two_prems name)
        | ListPremises => SOME (name, list_prems name)
        | TermArguments => SOME (name, list_args_zero_prems name)
    in
      if #name rule = "proof-bind" orelse #name rule = "rewrite" orelse
         String.isPrefix "th-lemma-" (#name rule) then []
      else List.mapPartial builtin names
    end

  val proof_rule_builtin_entries =
    List.concat (List.map proof_rule_builtin proof_rule_registry)

  val z3_builtin_dict = Library.dict_from_list
    (proof_rule_builtin_entries @ Constructors.entries @
     FpConstructors.entries @ [
    (* Z3 may retain the SMT-LIB Reals_Ints predicate in proof conclusions.
       Keep it available even when the translation-local inverse dictionary
       recorded the asserted application as a nullary term. *)
    ("is_int", SmtLib_Theories.K_zero_one intrealSyntax.mk_is_int),
    ("Char", fn _ => fn indices => fn args =>
      case (indices, args) of
        ([code], []) => z3_num_to_char (z3_natural code)
      | _ => SmtLib_Theories.decline "<z3_builtin_dict.Char>"
          "one character code index expected"),
    (* the following names are used as `(_ th-lemma ...)` indices. *)
    ("arith",           builtin_name "arith"),
    ("array",           builtin_name "array"),
    ("assign-bounds",   builtin_name "assign-bounds"),
    ("basic",           builtin_name "basic"),
    ("bit-blast",       builtin_name "bit-blast"),
    ("bv",              builtin_name "bv"),
    ("char",            builtin_name "char"),
    ("datatype",        builtin_name "datatype"),
    ("datatypes",       builtin_name "datatypes"),
    ("dt",              builtin_name "dt"),
    ("eq-propagate",    builtin_name "eq-propagate"),
    ("extensionality",  builtin_name "extensionality"),
    ("farkas",          builtin_name "farkas"),
    ("floating-point",  builtin_name "floating-point"),
    ("fp",              builtin_name "fp"),
    ("fpa",             builtin_name "fpa"),
    ("gomory-cut",      builtin_name "gomory-cut"),
    ("nla",             builtin_name "nla"),
    ("nia",             builtin_name "nia"),
    ("nonlinear",       builtin_name "nonlinear"),
    ("nonlinear-arith", builtin_name "nonlinear-arith"),
    ("nra",             builtin_name "nra"),
    ("re",              builtin_name "re"),
    ("regex",           builtin_name "regex"),
    ("regexp",          builtin_name "regexp"),
    ("seq",             builtin_name "seq"),
    ("sequence",        builtin_name "sequence"),
    ("sequences",       builtin_name "sequences"),
    ("str",             builtin_name "str"),
    ("string",          builtin_name "string"),
    ("strings",         builtin_name "strings"),
    (* Keep the lambda operand intact until [proofterm_maker] separates its
       bound variables from its proofterm body.  The marker is assigned the
       result type :'pt so it can occur among an enclosing rule's premises. *)
    ("proof-bind", SmtLib_Theories.K_zero_one (fn operand =>
      Term.mk_comb (Term.mk_var ("proof-bind",
        Type.--> (Term.type_of operand, pt_ty)), operand))),
    (* in `rewrite` proof rules, we currently ignore the indices (if they exist) *)
    ("rewrite",         (fn token => fn indices => fn prems =>
      zero_prems "rewrite" token [] prems)),
    ("th-lemma",        SmtLib_Theories.list_list (fn token => fn indices =>
      fn prems =>
        let
          (* Parsing this rule: (_ |th-lemma| arith farkas 1 1 1)
             The vertical bars have already been eliminated in the tokenizer, so
             we're already matching "th-lemma".

             The indices will be passed as [``arith``, ``farkas``, ``1``, ``1``,
             ``1``].  Preserve them as theory/subkind/proof indices so replay
             dispatch and diagnostics can report the exact indexed rule.

             We'll change the name of the rule to "th-lemma-<theory>" which will
             later hook into the theory-specific rule processing. *)
          val metadata = th_lemma_metadata_of_index_terms indices
          val theory_str = #theory metadata
          val name = "th-lemma-" ^ theory_str
        in
          th_lemma_prems name metadata prems
        end)),
    ("trans",           two_prems "trans"),
    ("select-store",    builtin_name "select-store"),
    ("triangle-eq",     builtin_name "triangle-eq"),

    (* Z3 proof dialect shims, keyed to a rule inventory measured over the
       4.11.2, 4.12.4, 4.13.0, 4.14.1, and 4.15.3 proof corpora:

       token/function        4.x corpus status                 decision
       iff                  not observed as a proof token      keep
       implies              not observed as a proof token      keep
       ~, binary            not observed as a proof token      keep
       ~, unary Int/Real    not observed as a proof token      keep
       _, negative/fraction not observed as a proof token      keep

       These are not proof rules; they let proof-local Z3 terms parse even
       when Z3 prints non-SMT-LIB spellings inside proofs.  The inventory did
       not show a corpus-dead extra shim to drop in those proofs, so all of
       them are kept. *)
    (* iff/implies use the shared proof constructor packet. *)
    (* fpa2bv uses Z3's n-ary extension of otherwise binary BV operators. *)
    ("concat", SmtLib_Theories.K_zero_list
      (z3_leftassoc "concat" wordsSyntax.mk_word_concat)),
    ("bvadd", SmtLib_Theories.K_zero_list
      (z3_leftassoc "bvadd" wordsSyntax.mk_word_add)),
    ("bvor", SmtLib_Theories.K_zero_list
      (z3_leftassoc "bvor" wordsSyntax.mk_word_or)),
    ("bvredand", SmtLib_Theories.K_zero_one wordsSyntax.mk_reduce_and),
    ("bvredor", SmtLib_Theories.K_zero_one wordsSyntax.mk_reduce_or),
    (* Complete Z3 4.x fpa2bv proof-term family.  [rm] is Z3 4.11.2's
       declaration spelling for its BV-to-rounding-mode operator;
       [bv2rm] is retained as the family spelling used by proof inventories. *)
    (* hi_fp_unspecified retains its shared explicit diagnostic entry. *)
    (* Z3's symbolic fp.to_real bridge contains its internal real-power
       operator.  HOL's ordinary [pow] has a natural exponent, so preserve
       this proof-local operator without assigning it the wrong semantics. *)
    ("^", SmtLib_Theories.K_zero_two (fn (base, exponent) =>
      Term.list_mk_comb
        (Term.mk_var ("z3_real_pow", boolSyntax.list_mk_fun
          ([realSyntax.real_ty, realSyntax.real_ty], realSyntax.real_ty)),
         [base, exponent]))),
    (* Equality/Int/Real ~ overloads use the shared constructor packet. *)
    ("_", SmtLib_Theories.zero_zero Literals.numeric),
    ("_", SmtLib_Theories.zero_zero Literals.word),
    (* The shared mkbv recipe reverses Z3's LSB-first argument list. *)
    (* extract[m:n] t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "extract[" token then
        let
          val args = String.extract (token, 8, NONE)
          val (m, args) = Lib.pair_of_list (String.fields (Lib.equal #":") args)
          val (n, args) = Lib.pair_of_list (String.fields (Lib.equal #"]") args)
          val _ = args = "" orelse
            SmtLib_Theories.decline "<z3_builtin_dict._>" "not extract[m:n]"
          val m = Library.parse_arbnum m
          val n = Library.parse_arbnum n
          val index_type = fcpLib.index_type (Arbnum.plus1 (Arbnum.- (m, n)))
          val m = numSyntax.mk_numeral m
          val n = numSyntax.mk_numeral n
        in
          fn t => wordsSyntax.mk_word_extract (m, n, t, index_type)
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not extract[m:n]")),
    (* (_ extractm n) t *)
    ("_", SmtLib_Theories.one_one (fn token => fn n_tm =>
      if String.isPrefix "extract" token then
        let
          val m_str = String.extract (token, 7, NONE)
          val m = Library.parse_arbnum m_str
          val n = Arbint.toNat (intSyntax.int_of_term n_tm)
          val index_type = fcpLib.index_type (Arbnum.plus1 (Arbnum.- (m, n)))
          val (m, n) = Lib.pair_map numSyntax.mk_numeral (m, n)
        in
          fn t => wordsSyntax.mk_word_extract (m, n, t, index_type)
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not extract<m> n")),
    (* Z3's bv*_i operators are its bv* with the SMT-LIB zero-divisor
       results (bv_decl_plugin.h); bvudiv0 t is bvudiv t 0, all ones under
       Z3's default hi_div0 (bv_rewriter.cpp) *)
    ("bvudiv_i", SmtLib_Theories.K_zero_two
      (SmtLib_Theories.mk_smt_bv "smt_bvudiv")),
    ("bvurem_i", SmtLib_Theories.K_zero_two wordsSyntax.mk_word_mod),
    ("bvsmod_i", SmtLib_Theories.K_zero_two
      (SmtLib_Theories.mk_smt_bv "smt_bvsmod")),
    (* bvudiv0 t *)
    ("bvudiv0", SmtLib_Theories.K_zero_one (fn t =>
      let
        val zero = wordsSyntax.mk_n2w (numSyntax.zero_tm, wordsSyntax.dim_of t)
      in
        SmtLib_Theories.mk_smt_bv "smt_bvudiv" (t, zero)
      end)),
    (* bvurem0 t *)
    ("bvurem0", SmtLib_Theories.K_zero_one (fn t =>
      let
        val zero = wordsSyntax.mk_n2w (numSyntax.zero_tm, wordsSyntax.dim_of t)
      in
        wordsSyntax.mk_word_mod (t, zero)
      end)),
    (* In [(_ map f) ...], Z3 treats the lifted function as an index rather
       than as an applied term.  The recorded Set slice uses Boolean [and],
       [or], and [not]; the Bag slice uses Int addition.  Preserve precisely
       those observed typed operators for the checked pointwise lowering. *)
    ("+", SmtLib_Theories.zero_zero (fn token =>
      if token = "+" then intSyntax.plus_tm
      else SmtLib_Theories.decline "<z3_builtin_dict.+>" "not an Int addition")),
    ("and", SmtLib_Theories.zero_zero (fn token =>
      if token = "and" then boolSyntax.conjunction
      else SmtLib_Theories.decline "<z3_builtin_dict.and>" "not a Boolean conjunction")),
    ("or", SmtLib_Theories.zero_zero (fn token =>
      if token = "or" then boolSyntax.disjunction
      else SmtLib_Theories.decline "<z3_builtin_dict.or>" "not a Boolean disjunction")),
    ("not", SmtLib_Theories.zero_zero (fn token =>
      if token = "not" then boolSyntax.negation
      else SmtLib_Theories.decline "<z3_builtin_dict.not>" "not a Boolean negation")),
    (* Z3 proofs write a single conjunct or disjunct as a unary [and] or
       [or], e.g. when rewriting an equation between applications of a
       one-field datatype constructor.  SMT-LIB requires at least two
       arguments, so only proofs accept the unary form, which means its
       argument. *)
    ("and", SmtLib_Theories.K_zero_one
      (SmtLib_Theories.typed_unary Type.bool Lib.I)),
    ("or", SmtLib_Theories.K_zero_one
      (SmtLib_Theories.typed_unary Type.bool Lib.I)),
    (* Likewise, Z3 proofs can write a sum of one term as a unary [+],
       e.g. [(+ 2)] when arithmetic rewriting leaves one summand; it means
       its argument. *)
    ("+", SmtLib_Theories.K_zero_one
      (SmtLib_Theories.typed_unary intSyntax.int_ty Lib.I)),
    ("+", SmtLib_Theories.K_zero_one
      (SmtLib_Theories.typed_unary realSyntax.real_ty Lib.I)),
    (* Z3 represents a binary function, such as seq.foldl's step, as a
       lambda over two indices, and its proofs select from it with both at
       once, e.g. [(select f 0 7)].  SMT-LIB's select takes one index; this
       means selecting with each index in turn. *)
    ("select", SmtLib_Theories.K_zero_list (fn args =>
      case args of
        array :: index :: (indices as _ :: _) =>
          List.foldl (fn (i, f) => SmtLib_Theories.typed_comb (f, i))
            array (index :: indices)
      | _ => SmtLib_Theories.decline "<z3_builtin_dict.select>"
          "not a select with several indices")),
    (* Z3's ArraysEx [(_ map f) a b] denotes the pointwise lift of [f].
       It is not part of SMT-LIB's ArraysEx dictionary, but Z3 emits it for
       the Int-array representation of bags.  Reconstructing the lambda is
       checked by ordinary beta/update replay; accepting only its indexed
       spelling keeps arbitrary proof-local indexed identifiers on the
       existing fallback path. *)
    ("_", fn token => fn indices => fn arrays =>
      let
        val _ = token = "map" orelse
          SmtLib_Theories.decline "<z3_builtin_dict._>" "not an array map"
        val f =
          case indices of
            [f] => f
          | _ => SmtLib_Theories.decline "<z3_builtin_dict._>" "map needs one function"
        val first =
          case arrays of
            first :: _ => first
          | [] => SmtLib_Theories.decline "<z3_builtin_dict._>" "map needs arrays"
        val (domain, _) = Type.dom_rng (Term.type_of first)
        val x = Term.variant
          (List.concat (List.map Term.free_vars (f :: arrays)))
          (Term.mk_var ("array_map_x", domain))
        (* A nested map is often immediately selected by its parent map.
           Contract that beta redex while parsing, so the recorded Set
           lowering [(_ map and) a ((_ map not) b)] reaches replay as the
           pointwise [a x /\ ~b x] proposition rather than an opaque lambda
           application. *)
        val has_update = SmtResource.exists_subterm
          combinSyntax.is_update_comb
        fun select array =
          case Lib.total Term.dest_abs array of
            SOME (variable, body) =>
              (* Keep a map over a store as an explicit application.  Z3's
                 following monotonicity step supplies exactly the equality
                 between these functions; contracting just one side would
                 obscure that checked congruence. *)
              if has_update body then Term.mk_comb (array, x)
              else Term.subst [{redex = variable, residue = x}] body
          | NONE => Term.mk_comb (array, x)
        val selections = List.map select arrays
      in
        Term.mk_abs (x, Term.list_mk_comb (f, selections))
      end),
    (* Z3 prints both legacy array_extArray[m:n] and indexed
       `(_ array-ext 0)` spellings across the pinned proof corpus. *)
    ("_", fn token => fn indices => fn args =>
      let
        val legacy = String.isPrefix "array_ext" token
        val indexed = token = "array-ext" andalso
          (case indices of
             [index] => intSyntax.int_of_term index = Arbint.zero
           | _ => false)
          handle Feedback.HOL_ERR _ => false
        val _ = if (legacy andalso List.null indices) orelse indexed then ()
          else SmtLib_Theories.decline "<z3_builtin_dict._>" "not array_ext..."
      in
        SmtLib_Theories.two_args (fn (t1, t2) =>
          Term.mk_comb (boolSyntax.mk_icomb
            (Term.prim_mk_const {Thy="HolSmt", Name="array_ext"}, t1), t2))
          args
      end),
    (* repeatn t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "repeat" token then
        let
          val n = Library.parse_arbnum (String.extract (token, 6, NONE))
          val n = numSyntax.mk_numeral n
        in
          fn t => wordsSyntax.mk_word_replicate (n, t)
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not repeat<n>")),
    (* zero_extendn t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "zero_extend" token then
        let
          val n = Library.parse_arbnum (String.extract (token, 11, NONE))
        in
          fn t => wordsSyntax.mk_w2w (t, fcpLib.index_type
            (Arbnum.+ (fcpLib.index_to_num (wordsSyntax.dim_of t), n)))
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not zero_extend<n>")),
    (* sign_extendn t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "sign_extend" token then
        let
          val n = Library.parse_arbnum (String.extract (token, 11, NONE))
        in
          fn t => wordsSyntax.mk_sw2sw (t, fcpLib.index_type
            (Arbnum.+ (fcpLib.index_to_num (wordsSyntax.dim_of t), n)))
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not sign_extend<n>")),
    (* rotate_leftn t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "rotate_left" token then
        let
          val n = Library.parse_arbnum (String.extract (token, 11, NONE))
          val n = numSyntax.mk_numeral n
        in
          fn t => wordsSyntax.mk_word_rol (t, n)
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not rotate_left<n>"))
  ])

  (***************************************************************************)
  (* turning terms into Z3 proofterms                                        *)
  (***************************************************************************)

  val zero_prems_pt = SmtLib_Theories.one_arg

  fun proofterm_of_term version = proofterm_of_term_for version false

  and proofterm_of_term_for version accepts_bind t =
  let
    val (hd, args) = boolSyntax.strip_comb t
    val name = Lib.fst (Term.dest_var hd)
      handle Feedback.HOL_ERR holerr =>
        raise ERR "proofterm_of_term"
          ("local proof subterm <" ^ Library.term_to_string t ^
           "> does not encode a Z3 proofterm: " ^ Feedback.message_of holerr)
    (* Z3 also emits `proof-bind` where no rule looks at the variables it
       binds.  There the wrapper carries no semantic content, so erase it
       instead of rejecting a proof Z3 actually produced. *)
    fun checked pt =
      case pt of
        PROOF_BIND (_, body) => if accepts_bind then pt else body
      | _ => pt
  in
    case lookup_rule version name of
      SOME rule =>
        (checked (proofterm_maker version (#replay_handler rule) args)
          handle Feedback.HOL_ERR holerr =>
            raise ERR "proofterm_of_term"
              ("malformed Z3 proof rule '" ^ name ^ "' in local proof subterm <" ^
               Library.term_to_string t ^ ">: " ^ Feedback.message_of holerr))
    | NONE =>
        if List.null args andalso String.isPrefix "@x" name then
          ID (proofterm_id name)
        else
          raise ERR "proofterm_of_term"
            (registry_lookup_failure version name ^
             " in local proof subterm <" ^ Library.term_to_string t ^ ">")
  end

  and one_prem_pt version accepts_bind f =
    SmtLib_Theories.two_args
      (f o Lib.apfst (proofterm_of_term_for version accepts_bind))

  and two_prems_pt version accepts_bind f =
    SmtLib_Theories.three_args (fn (t1, t2, t3) =>
      f (proofterm_of_term_for version accepts_bind t1,
         proofterm_of_term_for version accepts_bind t2, t3))

  and list_prems_pt version accepts_bind f =
    SmtLib_Theories.two_args (f o Lib.apfst
      (List.map (proofterm_of_term_for version accepts_bind) o Lib.fst o
       listSyntax.dest_list))

  and list_args_zero_prems_pt f = f o Lib.front_last

  and proof_bind_pt version = SmtLib_Theories.one_arg (fn operand =>
    let
      val (vars, body) = Term.strip_abs operand
      (* Z3 commonly puts a proof-producing rewrite under a lambda whose
         body is a SMT-LIB [let].  The ordinary term parser intentionally
         preserves lets, but proof-term dispatch needs to see the rule at
         the head.  Eliminate only the outer let layers here; this is a
         structural beta reduction and does not simplify proof terms. *)
      fun reduce_lets tm =
        case Lib.total boolSyntax.dest_let tm of
          NONE => tm
        | SOME (func, arg) =>
            reduce_lets (Term.beta_conv (Term.mk_comb (func, arg)))
      val body = reduce_lets body
      val _ = if Type.compare (Term.type_of body, pt_ty) = EQUAL then ()
        else
          raise ERR "proof_bind_pt"
            "unsupported proof-bind shape: body is not a proofterm"
      val pt = proofterm_of_term version body
    in
      (* Without a lambda operand there are no bound variables to preserve,
         and the wrapper degrades to the plain proofterm it wraps. *)
      if List.null vars then pt else PROOF_BIND (vars, pt)
    end)

  and th_lemma_metadata_of_term metadata_tm =
    case List.map stringSyntax.fromHOLstring
        (Lib.fst (listSyntax.dest_list metadata_tm)) of
      theory :: "" :: indices =>
        mk_th_lemma_metadata (theory, NONE, indices)
    | theory :: subkind :: indices =>
        mk_th_lemma_metadata (theory, SOME subkind, indices)
    | _ =>
        raise ERR "th_lemma_metadata_of_term"
          "malformed th-lemma metadata term"

  and th_lemma_prems_pt version accepts_bind f =
    SmtLib_Theories.three_args (fn (metadata_tm, pts_tm, concl) =>
      f (th_lemma_metadata_of_term metadata_tm,
         List.map (proofterm_of_term_for version accepts_bind)
          (Lib.fst (listSyntax.dest_list pts_tm)),
         concl))

  (* The `accepts_bind` flag records whether a rule consumes the variables a
     Z3 `proof-bind` premise binds; only nnf-neg, nnf-pos, and quant-intro
     do.  Everywhere else the wrapper is erased. *)
  and proofterm_maker version "and_elim" =
        one_prem_pt version false AND_ELIM
    | proofterm_maker version "apply_def" =
        one_prem_pt version false APPLY_DEF
    | proofterm_maker version "asserted" = zero_prems_pt ASSERTED
    | proofterm_maker version "commutativity" = zero_prems_pt COMMUTATIVITY
    | proofterm_maker version "def_axiom" = zero_prems_pt DEF_AXIOM
    | proofterm_maker version "elim_unused" = zero_prems_pt ELIM_UNUSED
    | proofterm_maker version "hypothesis" = zero_prems_pt HYPOTHESIS
    | proofterm_maker version "iff_false" =
        one_prem_pt version false IFF_FALSE
    | proofterm_maker version "iff_true" =
        one_prem_pt version false IFF_TRUE
    | proofterm_maker version "intro_def" = zero_prems_pt INTRO_DEF
    | proofterm_maker version "lemma" =
        one_prem_pt version false LEMMA
    | proofterm_maker version "monotonicity" =
        list_prems_pt version false MONOTONICITY
    | proofterm_maker version "mp" = two_prems_pt version false MP
    | proofterm_maker version "mp_eq" = two_prems_pt version false MP_EQ
    | proofterm_maker version "nnf_neg" =
        list_prems_pt version true NNF_NEG
    | proofterm_maker version "nnf_pos" =
        list_prems_pt version true NNF_POS
    | proofterm_maker version "not_or_elim" =
        one_prem_pt version false NOT_OR_ELIM
    | proofterm_maker version "proof_bind" = proof_bind_pt version
    | proofterm_maker version "quant_inst" =
        list_args_zero_prems_pt QUANT_INST
    | proofterm_maker version "quant_intro" =
        one_prem_pt version true QUANT_INTRO
    | proofterm_maker version "refl" = zero_prems_pt REFL
    | proofterm_maker version "rewrite" = zero_prems_pt REWRITE
    | proofterm_maker version "skolem" = zero_prems_pt SKOLEM
    | proofterm_maker version "symm" = one_prem_pt version false SYMM
    | proofterm_maker version "th_lemma[arith]" =
        th_lemma_prems_pt version false TH_LEMMA_ARITH
    | proofterm_maker version "th_lemma[array]" =
        th_lemma_prems_pt version false TH_LEMMA_ARRAY
    | proofterm_maker version "th_lemma[basic]" =
        th_lemma_prems_pt version false TH_LEMMA_BASIC
    | proofterm_maker version "th_lemma[bv]" =
        th_lemma_prems_pt version false TH_LEMMA_BV
    | proofterm_maker version "th_lemma[datatype]" =
        th_lemma_prems_pt version false TH_LEMMA_DATATYPE
    | proofterm_maker version "th_lemma[seq]" =
        th_lemma_prems_pt version false TH_LEMMA_SEQ
    | proofterm_maker version "th_lemma[char]" =
        th_lemma_prems_pt version false TH_LEMMA_CHAR
    | proofterm_maker version "th_lemma[advanced]" =
        th_lemma_prems_pt version false TH_LEMMA_ADVANCED
    | proofterm_maker version "trans" = two_prems_pt version false TRANS
    | proofterm_maker version "trans_star" =
        list_prems_pt version false TRANS_STAR
    | proofterm_maker version "true_axiom" = zero_prems_pt TRUE_AXIOM
    | proofterm_maker version "unit_resolution" =
        list_prems_pt version false UNIT_RESOLUTION
    | proofterm_maker _ handler =
        raise ERR "proofterm_maker"
          ("Z3 proof rule registry has no parser wrapper for replay handler '" ^
           handler ^ "'")

  (***************************************************************************)
  (* discovering FloatingPoint bit-decomposition rewrites                    *)
  (***************************************************************************)

  fun is_k_skolem version tm =
    Term.is_var tm andalso
    let
      val name = Lib.fst (Term.dest_var tm)
      val {prefix, ...} = fp_skolem_naming version
      val n = String.size name
      val prefix_size = String.size prefix
      fun digits i =
        i >= n orelse
        (Char.isDigit (String.sub (name, i)) andalso digits (i + 1))
    in
      n > prefix_size andalso String.isPrefix prefix name andalso
      digits prefix_size
    end

  fun dest_smtfp_bits tm =
  let
    val (head, args) = boolSyntax.strip_comb tm
    val {Thy, Name, ...} = Term.dest_thy_const head
  in
    if Thy = "smtfloat" andalso Name = "smtfp_bits" then
      case args of
        [sign, exponent, significand] => (sign, exponent, significand)
      | _ => raise ERR "dest_smtfp_bits" "three fields expected"
    else
      raise ERR "dest_smtfp_bits" "smtfp_bits expected"
  end

  fun bit_decomposition_of_rewrite mentions_fp version vars equation =
    let
      fun decomposition_shape () =
        let
          val (fp_var, fields) = boolSyntax.dest_eq equation
        in
          if not (mentions_fp (Term.type_of fp_var)) then NONE
          else
            let
              val (sign, exponent, significand) = dest_smtfp_bits fields
              fun extract_source field =
                let val (_, _, source, _) = wordsSyntax.dest_word_extract field
                in source end
              val bv_var = extract_source sign
              val high = extract_source exponent
              val low = extract_source significand
            in
              if Term.aconv bv_var high andalso Term.aconv bv_var low then
                SOME (fp_var, bv_var)
              else NONE
            end
        end
    in
      case Lib.total decomposition_shape () of
        SOME (SOME (fp_var, bv_var)) =>
          let
            (* This registry lookup deliberately sits outside the shape
               probe: once a private fpa2bv decomposition is recognized, a
               new Z3 anchor must declare its naming contract explicitly. *)
            val _ = is_k_skolem version bv_var orelse
              raise ERR "bit_decomposition_of_rewrite"
                ("fpa2bv skolem does not match the naming contract for " ^
                 "Z3 anchor " ^ version)
            val _ = HOLset.member (vars, bv_var) orelse
              raise ERR "bit_decomposition_of_rewrite"
                "undeclared k! skolem"
          in
            SOME {fp_var = fp_var, bv_var = bv_var, equation = equation}
          end
      | _ => NONE
    end

  fun discover_bit_decompositions proof =
  let
    val vars = proof_vars proof
    val version = proof_version proof
    val mentions_fp = SmtFpProve.new_type_mentions_fp ()
    val equations = ref (Redblackmap.mkDict Term.compare)
    fun add_decomposition (decomposition : bit_decomposition) decompositions =
      let
        val {bv_var, equation, ...} = decomposition
        val seen = Option.getOpt (Redblackmap.peek (!equations, bv_var), [])
      in
        if List.exists (fn saved => Term.aconv saved equation) seen then
          decompositions
        else
          (equations := Redblackmap.insert
             (!equations, bv_var, equation :: seen);
           decomposition :: decompositions)
      end
    fun collect (pt, decompositions) =
      (case pt of
        PROOF_BIND (_, body) => collect (body, decompositions)
      | _ =>
      let
        val decompositions =
          case pt of
            REWRITE equation =>
              (case bit_decomposition_of_rewrite
                  mentions_fp version vars equation of
                 SOME decomposition =>
                   add_decomposition decomposition decompositions
               | NONE => decompositions)
          | _ => decompositions
      in
        List.foldl collect decompositions (proofterm_premises pt)
      end)
    val decompositions = Redblackmap.foldl
      (fn (_, pt, found) => collect (pt, found)) [] (proof_steps proof)
  in
    update_proof_bit_decompositions proof (List.rev decompositions)
  end

  fun extend_proof proof (id, proofterm) =
    update_proof_steps proof
      (Redblackmap.insert (proof_steps proof, id, proofterm))

  (* Z3's proof dialect permits verbatim lambda terms in let bindings.  Keep
     the ordinary SMT-LIB term parser conservative, but enable genuine binder
     parsing for the two proof-term entry points below. *)
  (* Proof terms are not replayed as HOL [let] constants.  Z3 emits them
     freely in asserted clauses and in proof-bind lambdas, while the replay
     membership checks compare the beta-normal HOL shape.  Normalize the
     parser's let construction at the boundary (ordinary SMT-LIB parsing
     keeps lets intact elsewhere). *)
  fun reduce_z3_lets tm =
    case Lib.total boolSyntax.dest_let tm of
      NONE => tm
    | SOME (func, arg) =>
        reduce_z3_lets (Term.beta_conv (Term.mk_comb (func, arg)))

  fun z3_mk_let (bindings, body) =
    reduce_z3_lets (SmtLib_Parser.smtlib_mk_let (bindings, body))

  val z3_proof_cfg : SmtLib_Parser.parser_cfg = {
    mk_let_bindings = SmtLib_Parser.smtlib_mk_let_bindings,
    mk_let = z3_mk_let,
    mk_bound_var = Term.mk_var,
    lookup_binder_list = fn _ => NONE,
    record_binder_block = fn _ => (),
    parse_term_head = fn _ => fn _ => fn _ => NONE,
    symbol_key = SmtLib_Parser.proof_symbol_text,
    type_symbol_key = Lib.I,
    parse_choice = false,
    parse_lambda = true,
    parse_cpc_const = false
  }

  fun unknown_proof_rule token _ args =
    let
      val arg_types = List.map Term.type_of args
      val rule_ty = boolSyntax.list_mk_fun (arg_types, pt_ty)
    in
      Term.list_mk_comb (Term.mk_var (token, rule_ty), args)
    end

  fun parse_proof_term_with_unknown_rule head get_token (tydict, tmdict) =
    let
      val tmdict = Library.extend_dict
        ((head, unknown_proof_rule), tmdict)
    in
      SmtLib_Parser.parse_term_with_cfg z3_proof_cfg get_token
        (tydict, tmdict)
    end

  fun parse_known_proof_term head get_token state =
    (SmtLib_Parser.parse_term_with_cfg z3_proof_cfg get_token state)
    handle Feedback.HOL_ERR holerr =>
      if Feedback.top_structure_of holerr = "SmtLib_Parser" andalso
         Feedback.top_function_of holerr =
           SmtLib_Parser.unknown_symbol_origin then
        raise Feedback.HOL_ERR holerr
      else
        raise ERR "parse_proof_expression"
          ("proof rule '" ^ head ^ "' term parse failed: " ^
           Feedback.message_of holerr)

  (* Parse the legacy proof wrapper.  Keep the parser local to this module:
     proof definitions extend the term dictionary and proof graph as they are
     encountered, while the public entry points below only expose completed
     proofs. *)
  fun parse_definition get_token (tydict, tmdict, proof) =
    let
      val _ = Library.expect_token "(" (get_token ())
      val _ = Library.expect_token "(" (get_token ())
      val name = get_token ()
      val term = SmtLib_Parser.parse_term_with_cfg z3_proof_cfg
        get_token (tydict, tmdict)
      val _ = Library.expect_token ")" (get_token ())
      val _ = Library.expect_token ")" (get_token ())
    in
      if String.isPrefix "@x" name then
        let
          val tmdict = Library.extend_dict_unique
            ((name, SmtLib_Theories.K_zero_zero (Term.mk_var (name, pt_ty))),
             tmdict)
          val proof = extend_proof proof
            (proofterm_id name, proofterm_of_term (proof_version proof) term)
        in
          (tmdict, proof)
        end
      else
        (Library.extend_dict_unique
           ((name, SmtLib_Theories.K_zero_zero term), tmdict), proof)
    end

  fun parse_proof_expression get_token (tydict, tmdict, proof) rpars =
    let
      val _ = Library.expect_token "(" (get_token ())
      val head = get_token ()
    in
      if head = "let" then
        let
          val (tmdict, proof) = parse_definition get_token
            (tydict, tmdict, proof)
        in
          parse_proof_expression get_token (tydict, tmdict, proof) (rpars + 1)
        end
      else
        let
          val get_token' = Library.undo_look_ahead ["(", head] get_token
          val term =
            if Option.isSome (lookup_rule (proof_version proof) head) then
              parse_known_proof_term head get_token' (tydict, tmdict)
            else
              parse_proof_term_with_unknown_rule head get_token'
                (tydict, tmdict)
        in
          extend_proof proof
            (0, proofterm_of_term (proof_version proof) term) before Lib.funpow rpars
            (fn () => Library.expect_token ")" (get_token ())) ()
        end
    end

  fun parse_proof_decl get_token (tydict, tmdict, proof) rpars =
    let
      val _ = Library.expect_token "(" (get_token ())
      val head = get_token ()
    in
      if head = "proof" then
        parse_proof_expression get_token (tydict, tmdict, proof) (rpars + 1)
      else if head = "set-logic" then
        (get_token (); Library.expect_token ")" (get_token ());
         parse_proof_decl get_token (tydict, tmdict, proof) rpars)
      else if head = "declare-fun" then
        let
          val (term, tmdict) = SmtLib_Parser.parse_declare_fun get_token
            (tydict, tmdict)
          val proof = update_proof_vars proof
            (HOLset.add (proof_vars proof, term))
        in
          parse_proof_decl get_token (tydict, tmdict, proof) rpars
        end
      else if head = "error" then
        (get_token (); Library.expect_token ")" (get_token ());
         parse_proof_decl get_token (tydict, tmdict, proof) rpars)
      else
        parse_proof_expression
          (Library.undo_look_ahead ["(", head] get_token)
          (tydict, tmdict, proof) rpars
    end

  fun parse_proof get_token state =
    let
      val _ = Library.expect_token "(" (get_token ())
      val _ = Library.expect_token "(" (get_token ())
    in
      parse_proof_decl (Library.undo_look_ahead ["("] get_token) state 1
    end

  (***************************************************************************)
  (* parser for the ordinary Z3 release proof dialect *)
  fun parse_legacy_stream_with_version
    ((tydict, tmdict): SmtLib_Parser.dicts)
    (z3_version : string) (instream : TextIO.instream) : proof =
  let
    (* Resolve once, here: everything downstream -- rule lookup, gating and
       diagnostics -- then works with a tested anchor. *)
    val z3_version = resolve_version z3_version
    val _ = z3_char_result_terms () := []
    val string_witnesses = z3_string_witness_specs z3_version
    val _ = z3_char_result_terms () :=
      List.mapPartial (fn (_, witness) =>
        if Type.compare (z3_result_type (Term.type_of witness), z3_char_ty) =
           EQUAL then SOME witness else NONE) string_witnesses
    val tydict = Library.union_dict tydict z3_string_tydict
    (* Z3 writes generated sort names (such as [t0]) in the legacy
       term-shaped Seq annotations.  Give each declared proof sort a local
       marker so [(as seq.empty (Seq t0))] does not try to read [t0] as a
       numeral. *)
    val sort_markers : Term.term SmtLib_Parser.dict = Library.dict_from_list
      (List.mapPartial (fn (name,
          parsefns : Type.hol_type SmtLib_Parser.parse_fn list) =>
        case List.mapPartial (fn parsefn =>
          Lib.total (fn () => parsefn name [] []) ()) parsefns of
          ty :: _ => SOME (name, SmtLib_Theories.K_zero_zero
            (z3_seq_type_marker ty))
        | [] => NONE) (Redblackmap.listItems tydict))
    (* A sort and a term may share a name.  The marker is needed only as a
       legacy Seq annotation fallback, so never let it shadow a declared
       term at an ordinary term position. *)
    val tmdict = Library.union_dict sort_markers tmdict
    val tmdict = Library.union_dict tmdict
      (z3_string_tmdict z3_version)
    (* union of user-declared names and Z3's inference rule names *)
    val tmdict = Library.union_dict tmdict z3_builtin_dict
    (* Z3 4.11.2 reads seq.foldli but prints this historical name. *)
    val tmdict =
      case Redblackmap.peek (tmdict, "seq.foldli") of
        SOME parsers =>
          if z3_version = "4.11.2" then
            Redblackmap.insert (tmdict, "seq.fold_leftli", parsers)
          else tmdict
      | NONE => tmdict
    (* Proof equality on RegLan is extensional.  The source dictionary is
       deliberately unchanged, as HOL regex constructor equality is not
       language equivalence. *)
    val tmdict = Library.extend_dict
      (("=", Constructors.equality),
       tmdict)
    (* parse the stream *)
    val _ = if Library.trace() > 1 then
        Feedback.HOL_MESG "HolSmtLib: parsing Z3 proof"
      else ()
    val get_token = SmtLib_Parser.make_proof_stream_tokenizer instream
    val initial_proof = update_proof_vars (empty_proof z3_version)
      (List.foldl
        (fn ((_, witness), vars) => HOLset.add (vars, witness))
        Term.empty_tmset string_witnesses)
    val parsed = parse_proof get_token (tydict, tmdict, initial_proof)
    val proof = discover_bit_decompositions parsed
    val _ = if Library.trace () > 0 then
        (WARNING "parse_stream" ("ignoring token '" ^ get_token () ^
          "' (and perhaps others) after proof")
           handle Feedback.HOL_ERR _ => ())
      else ()
  in
    proof
  end

  fun parse_stream_with_version ((tydict, tmdict): SmtLib_Parser.dicts)
    (z3_version : string) (instream : TextIO.instream) : proof =
    parse_legacy_stream_with_version (tydict, tmdict) z3_version instream

  fun parse_stream dicts instream =
    parse_stream_with_version dicts unknown_z3_version instream

  (* Function 'parse_file' parses Z3's response to the SMT2
     (get-proof) command (for an unsatisfiable problem, with proofs
     enabled in Z3 4.x, i.e., using options
     "proof=true pp.simplify_implies=false").  'parse_file' takes three
     arguments: two dictionaries mapping names of types and terms (namely those
     declared in the SMT-LIB benchmark) to lists of parsing functions
     (cf. 'SmtLib_Parser.parse_file'); and the name of the proof
     file. *)

  fun parse_file_with_version dicts (z3_version : string)
    (path : string) : proof =
  let
    val instream = TextIO.openIn path
  in
    parse_stream_with_version dicts z3_version instream
      before TextIO.closeIn instream
  end

  fun parse_file dicts path =
    parse_file_with_version dicts unknown_z3_version path

in
  val parse_stream_with_version = parse_stream_with_version
  val parse_stream = parse_stream
  val parse_file = parse_file
end  (* local *)

end
