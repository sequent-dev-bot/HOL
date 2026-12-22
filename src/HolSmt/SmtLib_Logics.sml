(* Copyright (c) 2010-2011 Tjark Weber. All rights reserved. *)

(* SMT-LIB 2 logics *)

structure SmtLib_Logics =
struct

local

  val ERR = Feedback.mk_HOL_ERR "SmtLib_Logics"

  fun union_dicts (x::xs) =
    List.foldl (Lib.uncurry Library.union_dict o Lib.swap) x xs
    | union_dicts [] =
    raise ERR "union_dicts" "empty list"

  fun extend_dicts (types, terms) (extra_types, extra_terms) =
    (Library.union_dict types extra_types,
     Library.union_dict terms extra_terms)

  val union_metadata = List.concat

  (* because int-to-real conversions may be combined with :chainable
     and :{left,right}-assoc functions, 'one_int_to_real' converts *at
     most* (rather than exactly) one integer argument to real *)
  fun one_int_to_real (t1, t2) =
      (intrealSyntax.mk_real_of_int t1, t2)
    handle Feedback.HOL_ERR _ =>
      (t1, intrealSyntax.mk_real_of_int t2)
    handle Feedback.HOL_ERR _ =>
      (t1, t2)

  (* converts *at most* (rather than exactly) two integer arguments to
     reals (cf. 'one_int_to_real' *)
  fun two_ints_to_real (t1, t2) =
      (intrealSyntax.mk_real_of_int t1, intrealSyntax.mk_real_of_int t2)
    handle Feedback.HOL_ERR _ =>
      one_int_to_real (t1, t2)

  (* An int-to-real entry declines when its operands do not type after the
     conversion (two Int operands, say), so that the theories' own entries
     for that symbol get to parse them. *)
  fun coerced convert mk args =
    mk (convert args)
    handle Feedback.HOL_ERR err =>
      raise SmtLib_Theories.ParseDecline (Feedback.HOL_ERR err)

  fun mk_smt_rdiv (left, right) =
    Term.list_mk_comb
      (Term.prim_mk_const {Thy = "HolSmt", Name = "smt_rdiv"},
       [left, right])

  open SmtLib_Theories

  val BV_extension_tmentries = [
    extension_entry "Z3" "bvudiv_i" (soundness_audit_attributes no_attributes)
      ["Z3 proof alias for bvudiv"]
      (K_zero_two (mk_smt_bv "smt_bvudiv")),
    extension_entry "Z3" "bvurem_i" (soundness_audit_attributes no_attributes)
      ["Z3 proof alias for bvurem"]
      (K_zero_two wordsSyntax.mk_word_mod),
    extension_entry "Z3" "bvsdiv_i" (soundness_audit_attributes no_attributes)
      ["Z3 proof alias for bvsdiv"]
      (K_zero_two (mk_smt_bv "smt_bvsdiv")),
    extension_entry "Z3" "bvsrem_i" (soundness_audit_attributes no_attributes)
      ["Z3 proof alias for bvsrem"]
      (K_zero_two wordsSyntax.mk_word_rem)
  ]

  val BV_extension_tmdict = dictionary_of_entries BV_extension_tmentries
  val BV_extension_metadata =
    metadata_of_entries "Fixed_Size_BitVectors" "term" BV_extension_tmentries

  structure Strings_Ints =
  struct
    val tydict = union_dicts [Core.tydict, Ints.tydict,
      UnicodeStrings.tydict]
    val tmdict = union_dicts [Core.tmdict, Ints.tmdict,
      UnicodeStrings.tmdict]
    val metadata = union_metadata [Core.metadata, Ints.metadata,
      UnicodeStrings.metadata]
  end

  structure FP_Core =
  struct
    val tydict = union_dicts [Core.tydict, Ints.tydict, Reals.tydict,
      Fixed_Size_BitVectors.tydict, FloatingPoint.tydict]
    val tmdict = union_dicts [Core.tmdict, Ints.tmdict, Reals.tmdict,
      Fixed_Size_BitVectors.tmdict, FloatingPoint.tmdict, BV_extension_tmdict]
    val metadata = union_metadata [Core.metadata, Ints.metadata, Reals.metadata,
      Fixed_Size_BitVectors.metadata, FloatingPoint.metadata,
      BV_extension_metadata]
  end

  structure FP_Arrays =
  struct
    val tydict = union_dicts [FP_Core.tydict, ArraysEx.tydict]
    val tmdict = union_dicts [FP_Core.tmdict, ArraysEx.tmdict]
    val metadata = union_metadata [FP_Core.metadata, ArraysEx.metadata]
  end

  structure ALL =
  struct
    val tydict = union_dicts [Core.tydict, Ints.tydict, Reals.tydict,
      Reals_Ints.tydict, HO_Core.tydict, ArraysEx.tydict,
      Fixed_Size_BitVectors.tydict, FloatingPoint.tydict,
      UnicodeStrings.tydict, Seq_Extensions.tydict, Z3_Extensions.tydict]
    val tmdict = union_dicts [Core.tmdict, Ints.tmdict, Reals.tmdict,
      Reals_Ints.tmdict, HO_Core.tmdict, ArraysEx.tmdict,
      Fixed_Size_BitVectors.tmdict, FloatingPoint.tmdict,
      UnicodeStrings.tmdict, Seq_Extensions.tmdict, Z3_Extensions.tmdict,
      BV_extension_tmdict]
    val metadata = union_metadata [Core.metadata, Ints.metadata,
      Reals.metadata, Reals_Ints.metadata, HO_Core.metadata, ArraysEx.metadata,
      Fixed_Size_BitVectors.metadata, FloatingPoint.metadata,
      UnicodeStrings.metadata, Seq_Extensions.metadata,
      Z3_Extensions.metadata, BV_extension_metadata]
  end

in

  (* A parser normally has only a logic name, so `parsedicts_of_logic` stays
     deliberately solver-neutral.  Seq/Set/Bag add non-standard dialects;
     their entries are registered against both the solver and logic, then
     selected explicitly by solver-facing parsers and proof readers. *)
  type type_parse_fn =
    string -> Term.term list -> Type.hol_type list -> Type.hol_type
  type term_parse_fn = string -> Term.term list -> Term.term list -> Term.term
  type dialect_dicts =
    (string, type_parse_fn list) Redblackmap.dict *
    (string, term_parse_fn list) Redblackmap.dict
  type dialect_dictionary_registration = {
    solver : string,
    logic : string,
    dictionaries : dialect_dicts
  }

  val dialect_dictionary_registrations =
    ref ([] : dialect_dictionary_registration list)
  val default_dialect_dictionary_registrations =
    ref ([] : dialect_dictionary_registration list)

  fun register_dialect_dictionary registration =
    dialect_dictionary_registrations :=
      registration :: !dialect_dictionary_registrations

  (* In general, parsing is too liberal -- for instance, we do not
     check that the input satisfies the linearity constraints that are
     defined by various logics. Our aim is not to validate the SMT-LIB
     input, but merely to produce meaningful results for valid
     inputs. *)

  structure AUFLIA =
  struct
    val tydict = union_dicts [Core.tydict, Ints.tydict, ArraysEx.tydict]
    val tmdict = union_dicts [Core.tmdict, Ints.tmdict, ArraysEx.tmdict]
    val metadata = union_metadata [Core.metadata, Ints.metadata,
      ArraysEx.metadata]
  end

  structure AUFLIRA =
  struct
    val tydict = union_dicts [Core.tydict, Reals_Ints.tydict, ArraysEx.tydict]
    val tmdict = union_dicts [Core.tmdict, Reals_Ints.tmdict, ArraysEx.tmdict,
      (* "For every operator op with declaration (op Real Real s) for
         some sort s, and every term t1, t2 of sort Int and t of sort
         Real, the expression

         - (op t1 t) is syntactic sugar for (op (to_real t1) t)
         - (op t t1) is syntactic sugar for (op t (to_real t1))
         - (/ t1 t2) is syntactic sugar for (/ (to_real t1) (to_real t2))"

         We only implement this for the operators in
         {Core,Reals_Ints,ArraysEx}.tmdict. Implementing it in
         general, also for user-defined operators, would require a
         change to our parser architecture.

         A discussion on the SMT-LIB mailing list in October 2010
         (http://www.cs.nyu.edu/pipermail/smt-lib/2010/000403.html)
         was in favor of removing implicit conversions from the
         SMT-LIB language altogether, but this is not reflected in the
         SMT-LIB standard yet. *)

      Library.dict_from_list [
        ("=", chainable (coerced one_int_to_real boolSyntax.mk_eq)),
        ("-", leftassoc (coerced one_int_to_real realSyntax.mk_minus)),
        ("+", leftassoc (coerced one_int_to_real realSyntax.mk_plus)),
        ("*", leftassoc (coerced one_int_to_real realSyntax.mk_mult)),
        ("/", leftassoc (coerced two_ints_to_real mk_smt_rdiv)),
        ("<=", chainable (coerced one_int_to_real realSyntax.mk_leq)),
        ("<", chainable (coerced one_int_to_real realSyntax.mk_less)),
        (">=", chainable (coerced one_int_to_real realSyntax.mk_geq)),
        (">", chainable (coerced one_int_to_real realSyntax.mk_greater))
      ]]
    val metadata = union_metadata [Core.metadata, Reals_Ints.metadata,
      ArraysEx.metadata]
  end

  structure AUFNIRA = AUFLIRA

  structure LRA =
  struct
    val tydict = union_dicts [Core.tydict, Reals.tydict]
    val tmdict = union_dicts [Core.tmdict, Reals.tmdict]
    val metadata = union_metadata [Core.metadata, Reals.metadata]
  end

  structure QF_ABV =
  struct
    val tydict = union_dicts [Core.tydict, Ints.tydict,
      Fixed_Size_BitVectors.tydict, ArraysEx.tydict]
    val tmdict = union_dicts [Core.tmdict, Ints.tmdict,
      Fixed_Size_BitVectors.tmdict, ArraysEx.tmdict, BV_extension_tmdict]
    val metadata = union_metadata [Core.metadata, Ints.metadata,
      Fixed_Size_BitVectors.metadata, ArraysEx.metadata, BV_extension_metadata]
  end

  structure QF_AUFBV = QF_ABV
  structure QF_AUFLIA = AUFLIA

  structure QF_AX =
  struct
    val tydict = union_dicts [Core.tydict, ArraysEx.tydict]
    val tmdict = union_dicts [Core.tmdict, ArraysEx.tmdict]
    val metadata = union_metadata [Core.metadata, ArraysEx.metadata]
  end

  structure QF_BV =
  struct
    val tydict = union_dicts [Core.tydict, Ints.tydict,
      Fixed_Size_BitVectors.tydict]
    val tmdict = union_dicts [Core.tmdict, Ints.tmdict,
      Fixed_Size_BitVectors.tmdict, BV_extension_tmdict]
    val metadata = union_metadata [Core.metadata, Ints.metadata,
      Fixed_Size_BitVectors.metadata, BV_extension_metadata]
  end

  structure QF_IDL =
  struct
    val tydict = union_dicts [Core.tydict, Ints.tydict]
    val tmdict = union_dicts [Core.tmdict, Ints.tmdict]
    val metadata = union_metadata [Core.metadata, Ints.metadata]
  end

  structure QF_LIA = QF_IDL
  structure QF_LRA = LRA
  structure QF_NIA = QF_IDL
  structure QF_NRA = LRA
  structure QF_RDL = LRA

  structure QF_UF =
  struct
    val tydict = Core.tydict
    val tmdict = Core.tmdict
    val metadata = Core.metadata
  end

  structure QF_UFBV = QF_BV
  structure QF_UFIDL = QF_IDL
  structure QF_UFLIA = QF_IDL
  structure QF_UFLRA = LRA
  structure QF_UFNRA = LRA
  structure UFLRA = LRA
  structure UFNIA = QF_IDL

  structure QF_S = Strings_Ints
  structure QF_SLIA = Strings_Ints
  structure QF_SNIA = Strings_Ints
  (* The FP logic packets all include the complete FloatingPoint theory.
     The names carrying an A prefix additionally include ArraysEx; UF and
     LRA only constrain the fragment and add no symbols beyond FP_Core. *)
  structure FP = FP_Core
  structure FPLRA = FP_Core
  structure BVFP = FP_Core
  structure BVFPLRA = FP_Core
  structure UFFP = FP_Core
  structure UFBVFP = FP_Core
  structure ABVFP = FP_Arrays
  structure ABVFPLRA = FP_Arrays
  structure AUFBVFP = FP_Arrays

  structure QF_FP = FP_Core
  structure QF_FPLRA = FP_Core
  structure QF_FPBV = FP_Core
  structure QF_BVFP = FP_Core
  structure QF_BVFPLRA = FP_Core
  structure QF_UFFP = FP_Core
  structure QF_UFBVFP = FP_Core
  structure QF_ABVFP = FP_Arrays
  structure QF_ABVFPLRA = FP_Arrays
  structure QF_AUFBVFP = FP_Arrays

  structure ALIA = AUFLIA
  structure ANIA = AUFLIA
  structure ALIRA = AUFLIRA
  structure ANIRA = AUFNIRA
  structure BV = QF_BV
  structure LIA = QF_IDL
  structure NIA = QF_IDL
  structure NRA = LRA
  structure UF = QF_UF
  structure UFBV = QF_UFBV
  structure UFIDL = QF_UFIDL
  structure UFLIA = QF_UFLIA
  structure UFNRA = QF_UFNRA
  structure QF_ALIA = QF_AUFLIA
  structure QF_ANIA = QF_AUFLIA
  structure QF_AUFNIA = QF_AUFLIA
  structure QF_ALRA = AUFLIRA
  structure QF_ANRA = AUFNIRA
  structure QF_AUFLIRA = AUFLIRA
  structure QF_AUFNIRA = AUFNIRA

  structure QF_LIRA =
  struct
    val tydict = union_dicts [Core.tydict, Reals_Ints.tydict]
    val tmdict = union_dicts [Core.tmdict, Reals_Ints.tmdict]
    val metadata = union_metadata [Core.metadata, Reals_Ints.metadata]
  end

  structure QF_NIRA = QF_LIRA
  structure QF_UFLIRA = QF_LIRA
  structure QF_UFNIRA = QF_LIRA
  structure QF_DT = QF_UF
  structure QF_UFDT = QF_UF
  structure QF_UFDTLIA = QF_UFLIA
  structure QF_UFDTLIRA = QF_UFLIRA
  structure QF_UFDTNIA = QF_UFLIA
  structure UFDT = UF
  structure UFDTLIA = UFLIA
  structure UFDTLIRA = QF_UFLIRA
  structure UFDTNIA = UFNIA
  structure UFDTNIRA = QF_UFNIRA
  structure AUFDTLIA = AUFLIA
  structure AUFDTLIRA = AUFLIRA
  structure AUFDTNIRA = AUFNIRA
  structure UFBVDT = UFBV
  structure AUFBVDT = QF_AUFBV
  structure AUFBVDTLIA = QF_AUFBV
  structure AUFBVDTNIA = QF_AUFBV

  structure AUFBVDTNIRA =
  struct
    val tydict = union_dicts [Core.tydict, Reals_Ints.tydict,
      Fixed_Size_BitVectors.tydict, ArraysEx.tydict]
    val tmdict = union_dicts [Core.tmdict, Reals_Ints.tmdict,
      Fixed_Size_BitVectors.tmdict, ArraysEx.tmdict, BV_extension_tmdict]
    val metadata = union_metadata [Core.metadata, Reals_Ints.metadata,
      Fixed_Size_BitVectors.metadata, ArraysEx.metadata,
      BV_extension_metadata]
  end

  (* structural term/type helpers shared via Library (see Library.sml) *)
  val type_contains = Library.type_contains
  val type_contains_int = Library.type_contains_int
  val type_contains_real = Library.type_contains_real
  val type_contains_word = Library.type_contains_word
  val type_contains_string = Library.type_contains_string
  val type_contains_native_string = Library.type_contains_native_string
  val smt_string_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "smtstr", Args = []}
  val reglan_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "reglan", Args = []}
  val same_const = Library.same_const

  fun term_children tm =
    if Term.is_comb tm then
      let val (operator, operand) = Term.dest_comb tm
      in [operator, operand] end
    else if Term.is_abs tm then [#2 (Term.dest_abs tm)]
    else []

  (* These checks depend on the term, not on the path that reached it.
     Use physical identity: opening alpha-equivalent abstractions can
     expose different variable names. Keep a recent-node cache so long
     runs of equal-looking, independently built terms cannot cause
     quadratic bucket scans. Eviction never stops the traversal. *)
  fun walk_terms children roots =
    let
      val seen = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 15, plateau = 127}
      val recent = Array.array (8, boolSyntax.T)
      val next = ref 0
      fun remember tm =
        (* Chained relations reuse an operand in adjacent applications.
           Keep the last completed nodes across a reset so encountering
           one immediately after the reset does not reopen its whole DAG. *)
        (if SmtPointerTable.size seen = 256 then
           (SmtPointerTable.clear seen;
            Array.app (fn saved => SmtPointerTable.insert seen saved ()) recent)
         else ();
         Array.update (recent, !next, tm);
         next := (!next + 1) mod Array.length recent;
         SmtPointerTable.insert seen tm ())
      fun walk tm =
        if Term.is_comb tm orelse Term.is_abs tm then
          case SmtPointerTable.lookup seen tm of
            SOME () => ()
          | NONE => (List.app walk (children tm); remember tm)
        else List.app walk (children tm)
    in List.app walk roots end

  fun exists_term predicate roots =
    let
      exception Found
      fun descend tm = if predicate tm then raise Found else term_children tm
      (* Small atoms and early hits need no memo table. *)
      fun scan _ [] = ()
        | scan 0 pending = walk_terms descend pending
        | scan remaining (tm :: pending) =
            scan (remaining - 1) (descend tm @ pending)
    in (scan 16 roots; false) handle Found => true end

  fun is_numeric_literal tm =
    Lib.can intSyntax.int_of_term tm orelse
    Lib.can realSyntax.int_of_term tm

  fun is_nonlinear_product tm =
    let val (rator, rands) = boolSyntax.strip_comb tm
    in
      (same_const intSyntax.mult_tm rator orelse
       same_const realSyntax.mult_tm rator) andalso
      (case rands of
         [x, y] => not (is_numeric_literal x orelse is_numeric_literal y)
       (* 'subterms' enumerates every rator application, so a partial
          application such as (mult_tm $ x) shows up here with a single
          operand.  It is not itself a product occurrence: the saturated
          application is present separately in the 'subterms' list and is
          judged by the [x, y] branch.  Classifying partial applications
          as nonlinear would flag every multiplication, including the
          linear (2 * x) and the ground literal product (2 * 3). *)
       | _ => false)
    end
    handle Feedback.HOL_ERR _ => false

  datatype arith_fragment = NO_ARITH | LINEAR | NONLINEAR | DIFFERENCE

  type surface_flags = {
    arrow_sort_used : bool,
    lambda_used : bool,
    apply_operator_used : bool,
    partial_application_used : bool
  }

  val empty_surface_flags : surface_flags = {
    arrow_sort_used = false,
    lambda_used = false,
    apply_operator_used = false,
    partial_application_used = false
  }

  (* [FS] is cvc5's finite-sets marker on a logic name, not an SMT-LIB
     stem: its trailing [S] would otherwise read as the strings theory. *)
  fun strip_finite_set_suffix logic =
    if String.isSuffix "FS" logic andalso String.size logic > 2 then
      SOME (String.substring (logic, 0, String.size logic - 2))
    else
      NONE

  fun logic_stem logic =
    let
      val stem =
        if String.isPrefix "QF_" logic then
          String.extract (logic, 3, NONE)
        else
          logic
    in
      Option.getOpt (strip_finite_set_suffix stem, stem)
    end

  fun arith_fragment_of_stem stem =
    if String.isSuffix "IDL" stem orelse String.isSuffix "RDL" stem then
      DIFFERENCE
    else if String.isSuffix "LIA" stem orelse
            String.isSuffix "LRA" stem orelse
            String.isSuffix "LIRA" stem then
      LINEAR
    else if String.isSuffix "NIA" stem orelse
            String.isSuffix "NRA" stem orelse
            String.isSuffix "NIRA" stem then
      NONLINEAR
    else
      NO_ARITH

  local
    (* Names with the same theory symbols share both dictionaries and
       metadata. Their fragment restrictions are checked separately. *)
    fun parsedicts_of_logic (logic : string) =
      case logic of
        "ALL" => SOME (ALL.tydict, ALL.tmdict, ALL.metadata)
      | "QF_S" | "S" | "QF_SLIA" | "SLIA" | "QF_SNIA" | "SNIA" =>
          SOME (QF_S.tydict, QF_S.tmdict, QF_S.metadata)
      | "FP" | "FPLRA" | "BVFP" | "BVFPLRA" | "UFFP" | "UFBVFP"
      | "QF_FP" | "QF_FPLRA" | "QF_FPBV" | "QF_BVFP" | "QF_BVFPLRA"
      | "QF_UFFP" | "QF_UFBVFP" =>
          SOME (FP.tydict, FP.tmdict, FP.metadata)
      | "ABVFP" | "ABVFPLRA" | "AUFBVFP"
      | "QF_ABVFP" | "QF_ABVFPLRA" | "QF_AUFBVFP" =>
          SOME (ABVFP.tydict, ABVFP.tmdict, ABVFP.metadata)
      | "ALIA" | "ANIA" | "AUFLIA" | "AUFDTLIA"
      | "QF_ALIA" | "QF_ANIA" | "QF_AUFLIA" | "QF_AUFNIA" =>
          SOME (AUFLIA.tydict, AUFLIA.tmdict, AUFLIA.metadata)
      | "ALIRA" | "ANIRA" | "AUFLIRA" | "AUFNIRA" | "AUFDTLIRA" | "AUFDTNIRA"
      | "QF_ALRA" | "QF_ANRA" | "QF_AUFLIRA" | "QF_AUFNIRA" =>
          SOME (AUFLIRA.tydict, AUFLIRA.tmdict, AUFLIRA.metadata)
      | "AUFBVDT" | "AUFBVDTLIA" | "AUFBVDTNIA" | "QF_ABV" | "QF_AUFBV" =>
          SOME (QF_ABV.tydict, QF_ABV.tmdict, QF_ABV.metadata)
      | "AUFBVDTNIRA" =>
          SOME (AUFBVDTNIRA.tydict, AUFBVDTNIRA.tmdict, AUFBVDTNIRA.metadata)
      | "BV" | "UFBV" | "UFBVDT" | "QF_BV" | "QF_UFBV" =>
          SOME (QF_BV.tydict, QF_BV.tmdict, QF_BV.metadata)
      | "LIA" | "NIA" | "UFIDL" | "UFDTLIA" | "UFDTNIA" | "UFLIA" | "UFNIA"
      | "QF_IDL" | "QF_LIA" | "QF_NIA" | "QF_UFDTLIA" | "QF_UFDTNIA"
      | "QF_UFIDL" | "QF_UFLIA" =>
          SOME (QF_IDL.tydict, QF_IDL.tmdict, QF_IDL.metadata)
      | "LRA" | "NRA" | "UFLRA" | "UFNRA"
      | "QF_LRA" | "QF_NRA" | "QF_RDL" | "QF_UFLRA" | "QF_UFNRA" =>
          SOME (LRA.tydict, LRA.tmdict, LRA.metadata)
      | "UF" | "UFDT" | "QF_DT" | "QF_UF" | "QF_UFDT" =>
          SOME (QF_UF.tydict, QF_UF.tmdict, QF_UF.metadata)
      | "UFDTLIRA" | "UFDTNIRA" | "QF_LIRA" | "QF_NIRA" | "QF_UFDTLIRA"
      | "QF_UFLIRA" | "QF_UFNIRA" =>
          SOME (QF_LIRA.tydict, QF_LIRA.tmdict, QF_LIRA.metadata)
      | "QF_AX" => SOME (QF_AX.tydict, QF_AX.tmdict, QF_AX.metadata)
      | _ => NONE

    (* cvc5's HO_ prefix adds HO-Core to the underlying logic. *)
    fun split_ho_prefix logic =
      if String.isPrefix "HO_" logic andalso
         not (String.isPrefix "HO_HO_" logic) then
        (true, String.extract (logic, 3, NONE))
      else (false, logic)

    fun lookup origin logic =
      let
        val (higher_order, name) = split_ho_prefix logic
        fun find base =
          case parsedicts_of_logic base of
            SOME packet => (higher_order, packet)
          | NONE =>
              case strip_finite_set_suffix base of
                SOME shorter => find shorter
              | NONE =>
                  raise ERR origin
                    ("unknown logic '" ^
                     (if higher_order then logic else base) ^ "'")
      in
        find name
      end
    fun fragment (_, "ALL") = {
          quantifiers = true, uninterpreted = true, arrays = true,
          arith = NONLINEAR, ints = true, reals = true, bitvectors = true,
          strings = true, floatingpoint = true, datatypes = true,
          higher_order = true
        }
      | fragment (higher_order, logic) =
        let
          val stem = logic_stem logic
          val arith = arith_fragment_of_stem stem
          val strings = String.isSubstring "S" stem
          val floatingpoint = String.isSubstring "FP" stem
          val datatypes = String.isSubstring "DT" stem
          val bitvectors = String.isSubstring "BV" stem orelse floatingpoint
          val ints =
            strings orelse bitvectors orelse
            String.isSuffix "IDL" stem orelse
            String.isSuffix "LIA" stem orelse
            String.isSuffix "NIA" stem orelse
            String.isSuffix "LIRA" stem orelse
            String.isSuffix "NIRA" stem
          val reals =
            floatingpoint orelse
            String.isSuffix "RDL" stem orelse
            String.isSuffix "LRA" stem orelse
            String.isSuffix "NRA" stem orelse
            String.isSuffix "LIRA" stem orelse
            String.isSuffix "NIRA" stem
        in {
          quantifiers = not (String.isPrefix "QF_" logic),
          uninterpreted = String.isSubstring "UF" stem,
          arrays = String.isPrefix "A" stem,
          arith = arith,
          ints = ints,
          reals = reals,
          bitvectors = bitvectors,
          strings = strings,
          floatingpoint = floatingpoint,
          datatypes = datatypes,
          higher_order = higher_order
        } end
  in
    fun logic_fragment_of_logic logic = fragment (split_ho_prefix logic)

    fun parsedicts_of_logic logic =
      case lookup "parsedicts_of_logic" logic of
        (true, (types, terms, _)) =>
          extend_dicts (types, terms) (HO_Core.tydict, HO_Core.tmdict)
      | (false, (types, terms, _)) => (types, terms)

    (* returns the symbol metadata used to build the parse dictionaries *)
    fun metadata_of_logic logic =
      case lookup "metadata_of_logic" logic of
        (true, (_, _, metadata)) => union_metadata [metadata, HO_Core.metadata]
      | (false, (_, _, metadata)) => metadata
  end

  fun is_linear_arith_logic logic =
    case #arith (logic_fragment_of_logic logic) of
      LINEAR => true
    | DIFFERENCE => true
    | _ => false

  fun term_type_contains pred tm = type_contains pred (Term.type_of tm)

  fun symbol_name tm =
    let val (rator, _) = boolSyntax.strip_comb tm
    in
      if Term.is_var rator then SOME (Lib.fst (Term.dest_var rator))
      else if Term.is_const rator then
        SOME (#Name (Term.dest_thy_const rator))
      else NONE
    end
    handle Feedback.HOL_ERR _ => NONE

  fun symbol_name_is_prefix prefix tm =
    case symbol_name tm of
      SOME name => String.isPrefix prefix name
    | NONE => false

  (* String operators are genuine theory constants.  Other prefix tests below
     remain for parser encodings whose operators are intentionally variables. *)
  fun term_mentions_smtstring_theory tm =
    case Lib.total Term.dest_thy_const
      (Lib.fst (boolSyntax.strip_comb tm)) of
      SOME {Thy, ...} => Thy = "smtstring" orelse Thy = "smtstringz3"
    | NONE => false

  fun term_mentions_reglan tm =
    term_type_contains (fn ty => Type.compare (ty, reglan_ty) = EQUAL) tm
    orelse term_mentions_smtstring_theory tm

  fun type_is_smtfloat ty =
    let val {Thy, Tyop, ...} = Type.dest_thy_type ty
    in
      Thy = "smtfloat" andalso
      (Tyop = "smtfp" orelse Tyop = "smt_rounding")
    end
    handle Feedback.HOL_ERR _ => false

  fun term_mentions_smtfloat_theory tm =
    case Lib.total Term.dest_thy_const
      (Lib.fst (boolSyntax.strip_comb tm)) of
      SOME {Thy, ...} => Thy = "smtfloat"
    | NONE => false

  fun term_mentions_floatingpoint tm =
    term_type_contains type_is_smtfloat tm orelse
    term_mentions_smtfloat_theory tm

  fun free_datatype_tyinfo tyinfo =
    not (List.null (TypeBasePure.constructors_of tyinfo)) andalso
    Lib.can TypeBasePure.nchotomy_of tyinfo andalso
    Lib.can TypeBasePure.case_def_of tyinfo andalso
    Lib.can TypeBasePure.induction_of tyinfo

  fun type_is_builtin_sort ty =
    Type.compare (ty, Type.bool) = EQUAL orelse
    Type.compare (ty, numSyntax.num) = EQUAL orelse
    Type.compare (ty, intSyntax.int_ty) = EQUAL orelse
    Type.compare (ty, realSyntax.real_ty) = EQUAL orelse
    Type.compare (ty, stringSyntax.string_ty) = EQUAL orelse
    Type.compare (ty, smt_string_ty) = EQUAL orelse
    Type.compare (ty, reglan_ty) = EQUAL orelse
    type_is_smtfloat ty orelse
    (* The finite-cardinality test also descends into function types. *)
    Lib.can Type.dom_rng ty orelse
    Lib.can fcpSyntax.dest_numeric_type ty orelse
    (case Lib.total Type.dest_type ty of
       SOME ("itself", [_]) => true
     | _ => false) orelse
    Lib.can wordsSyntax.dest_word_type ty

  fun type_is_typebase_datatype ty =
    not (Type.is_vartype ty) andalso
    not (type_is_builtin_sort ty) andalso
    (case TypeBase.fetch ty of
       SOME tyinfo => free_datatype_tyinfo tyinfo
     | NONE => false)
    handle Feedback.HOL_ERR _ => false

  fun type_is_native_datatype_sort ty =
    Type.compare (ty, oneSyntax.one_ty) = EQUAL orelse
    (Lib.can listSyntax.dest_list_type ty andalso
     not (type_contains_native_string ty))

  fun type_is_datatype_sort ty =
    (Type.is_vartype ty andalso
     String.isPrefix "'smtlib_dt_" (Type.dest_vartype ty)) orelse
    type_is_native_datatype_sort ty orelse
    type_is_typebase_datatype ty

  (* Core.distinct is represented by HOL's ALL_DISTINCT over an internal list.
     The list is an encoding detail, not an SMT datatype sort.  Inspect the
     encoded elements, but do not classify the wrapper list itself.  Likewise,
     the payload of SmtStr is the private representation of SMT String, not a
     user-visible SMT datatype. *)
  fun assertions_mention_datatype_sort ignore_native_sequences assertions =
    let
      exception Found
      fun type_is_visible_datatype_sort ty =
        type_is_datatype_sort ty andalso
        not (ignore_native_sequences andalso
             Lib.can listSyntax.dest_list_type ty)
      (* The unconditional descent into list elements is safe in both
         settings: when sequences are ignored the predicate excludes list
         types and the descent is wanted, and when they are not, every list
         type is already a datatype sort except HOL's own :string, whose
         :char element is not one either. *)
      val type_contains_visible_datatype =
        Library.type_contains type_is_visible_datatype_sort
      fun descend tm =
        if Term.is_comb tm then
          (* The result type is a codomain of the operator's type. *)
          let val (operator, operand) = Term.dest_comb tm in
            if Term.is_const operator then
              let val {Thy, Name, ...} = Term.dest_thy_const operator in
                if Thy = "smtstring" andalso Name = "SmtStr" then []
                else if same_const listSyntax.all_distinct_tm operator then
                  case Lib.total listSyntax.dest_list operand of
                      SOME (elements, _) => elements
                    | NONE => [operator, operand]
                else [operator, operand]
              end
            else [operator, operand]
          end
        else if type_contains_visible_datatype (Term.type_of tm) then
          raise Found
        else term_children tm
    in
      (walk_terms descend assertions; false) handle Found => true
    end

  fun term_mentions_string_theory tm =
    (type_contains_string o Term.type_of) tm
    orelse term_mentions_reglan tm

  (* Unlike the string and floating-point theories, no bitvector symbol is
     parsed into an abstract constant, so there is no bare-name rung here: the
     SMT-LIB bitvector operators all become `wordsSyntax` constants, which this
     exemption never sees.  A bare "bv" prefix would only ever match a user
     symbol that happens to be named `bvar`, `bvec`, ... *)
  fun term_mentions_bitvector_theory tm =
    (type_contains_word o Term.type_of) tm
    orelse symbol_name_is_prefix "smtlib_bv" tm

  fun type_contains_free_sort ty =
    type_contains
      (fn ty =>
        Type.is_vartype ty andalso
        let val name = Type.dest_vartype ty
        in
          not (String.isPrefix "'smtlib_RegLan" name) andalso
          not (String.isPrefix "'smtlib_dt_" name)
        end)
      ty

  fun is_uninterpreted_operator_application tm =
    let val (rator, rands) = boolSyntax.strip_comb tm
    in Term.is_var rator andalso not (List.null rands) end
    handle Feedback.HOL_ERR _ => false

  fun is_arith_relation tm =
    let
      val (rator, rands) = boolSyntax.strip_comb tm
      fun rel r =
        same_const intSyntax.leq_tm r orelse
        same_const intSyntax.less_tm r orelse
        same_const intSyntax.geq_tm r orelse
        same_const intSyntax.greater_tm r orelse
        same_const realSyntax.leq_tm r orelse
        same_const realSyntax.less_tm r orelse
        same_const realSyntax.geq_tm r orelse
        same_const realSyntax.greater_tm r
    in
      if rel rator andalso List.length rands = 2 then
        SOME rands
      else
        let val (lhs, rhs) = boolSyntax.dest_eq tm
        in
          if (type_contains_int o Term.type_of) lhs orelse
             (type_contains_real o Term.type_of) lhs orelse
             (type_contains_int o Term.type_of) rhs orelse
             (type_contains_real o Term.type_of) rhs then
            SOME [lhs, rhs]
          else
            NONE
        end
        handle Feedback.HOL_ERR _ => NONE
    end
    handle Feedback.HOL_ERR _ => NONE

  fun is_clear_non_difference_sum tm =
    let val (rator, rands) = boolSyntax.strip_comb tm
    in
      (same_const intSyntax.plus_tm rator orelse
       same_const realSyntax.plus_tm rator) andalso
      (case rands of
         [x, y] => not (is_numeric_literal x orelse is_numeric_literal y)
       | _ => false)
    end
    handle Feedback.HOL_ERR _ => false

  fun is_clear_difference_logic_atom_violation tm =
    case is_arith_relation tm of
      SOME sides =>
        List.exists
          (fn side => exists_term is_clear_non_difference_sum [side])
          sides
    | NONE => false

  fun term_has_word_subterm tm =
    exists_term (type_contains_word o Term.type_of) [tm]

  fun is_bv_logic_pure_int_atom tm =
    case is_arith_relation tm of
      SOME _ => not (term_has_word_subterm tm)
    | NONE => false

  fun fragment_violation_diagnostic logic
      (surface_flags : surface_flags) assertions =
    let
      val fragment = logic_fragment_of_logic logic
      val all_subterms = Portable.HOLSusp.delay (fn () =>
        let
          val terms = ref []
          fun collect tm = (terms := tm :: !terms; term_children tm)
          val _ = walk_terms collect assertions
        in List.rev (!terms) end)
      fun some_subterm p = List.exists p (Portable.HOLSusp.force all_subterms)
      (* A function head's type contains the result types of all its
         applications. Stripped constant heads also occur as subterms. *)
      fun some_nonapplication p =
        some_subterm (fn tm => not (Term.is_comb tm) andalso p tm)
      fun has_sort p = some_nonapplication (p o Term.type_of)
      fun has_int () = has_sort type_contains_int
      fun qf_violation () =
        not (#quantifiers fragment) andalso
        exists_term
          (fn tm => boolSyntax.is_forall tm orelse boolSyntax.is_exists tm)
          assertions
      fun nonlinear_violation () =
        is_linear_arith_logic logic andalso some_subterm is_nonlinear_product
      fun difference_violation () =
        #arith fragment = DIFFERENCE andalso
        some_subterm is_clear_difference_logic_atom_violation
      fun uf_operator_violation () =
        not (#uninterpreted fragment) andalso not (#arrays fragment) andalso
        some_subterm
          (fn tm =>
            is_uninterpreted_operator_application tm andalso
            not (not (#floatingpoint fragment) andalso
                 (#strings fragment orelse #bitvectors fragment) andalso
                 symbol_name_is_prefix "smtlib_" tm) andalso
            not (#floatingpoint fragment andalso
                 term_mentions_floatingpoint tm) andalso
            not (#strings fragment andalso term_mentions_string_theory tm)
            andalso
            not (#bitvectors fragment andalso
                 term_mentions_bitvector_theory tm))
      fun bv_int_atom_violation () =
        logic <> "ALL" andalso #bitvectors fragment andalso
        #arith fragment = NO_ARITH andalso has_int () andalso
        some_subterm is_bv_logic_pure_int_atom
      fun int_sort_violation () =
        not (#ints fragment) andalso has_int ()
      fun real_sort_violation () =
        not (#reals fragment) andalso has_sort type_contains_real
      fun bitvector_sort_violation () =
        not (#bitvectors fragment) andalso has_sort type_contains_word
      fun string_sort_violation () =
        not (#strings fragment) andalso
        (has_sort type_contains_string orelse
         some_nonapplication term_mentions_reglan)
      fun floatingpoint_sort_violation () =
        not (#floatingpoint fragment) andalso
        some_nonapplication term_mentions_floatingpoint
      (* HOL lists may encode native Seq rather than SMT datatypes. *)
      fun datatype_sort_violation () =
        not (#datatypes fragment) andalso
        assertions_mention_datatype_sort (#strings fragment) assertions
      fun free_sort_violation () =
        not (#uninterpreted fragment) andalso not (#arrays fragment) andalso
        has_sort type_contains_free_sort
      fun higher_order_violation () =
        if #higher_order fragment then NONE
        else if #partial_application_used surface_flags then
          SOME "partial application"
        else if #apply_operator_used surface_flags then
          SOME "apply operator"
        else if #lambda_used surface_flags then
          SOME "lambda"
        else if #arrow_sort_used surface_flags then
          SOME "arrow sort"
        else NONE
    in
      case higher_order_violation () of
        SOME kind =>
          SOME ("higher-order construct (" ^ kind ^
            ") is outside logic fragment " ^ logic)
      | NONE => if qf_violation () then
        SOME ("quantified formula is outside logic fragment " ^ logic)
      else if nonlinear_violation () then
        SOME ("nonlinear arithmetic product is outside logic fragment " ^
              logic)
      else if difference_violation () then
        SOME ("difference logic atom shape is outside logic fragment " ^
              logic)
      else if uf_operator_violation () then
        SOME ("uninterpreted function application is outside logic fragment " ^
              logic)
      else if bv_int_atom_violation () then
        SOME ("integer atom is outside bit-vector logic fragment " ^
              logic)
      else if int_sort_violation () then
        SOME ("integer term sort is outside logic fragment " ^ logic)
      else if real_sort_violation () then
        SOME ("real term sort is outside logic fragment " ^ logic)
      else if bitvector_sort_violation () then
        SOME ("bit-vector term sort is outside logic fragment " ^ logic)
      else if string_sort_violation () then
        SOME ("string term sort is outside logic fragment " ^ logic)
      else if floatingpoint_sort_violation () then
        SOME ("floating-point term sort is outside logic fragment " ^ logic)
      else if datatype_sort_violation () then
        SOME ("datatype sort is outside logic fragment " ^ logic)
      else if free_sort_violation () then
        SOME ("free sort is outside logic fragment " ^ logic)
      else
        NONE
    end

  (* Extends the standard logic packet with entries for exactly one solver
     dialect.  Multiple registrations compose, so the theory tasks can add
     solver-neutral Seq, cvc5 Set/Bag, and Z3 Set entries independently. *)
  fun parsedicts_of_solver_logic solver logic =
    let
      val known_solver =
        solver = "Z3" orelse solver = "cvc5" orelse
        List.exists (fn ({solver = registered_solver, ...}
                          : dialect_dictionary_registration) =>
          solver = registered_solver) (!dialect_dictionary_registrations)
      val _ =
        if known_solver then ()
        else raise ERR "parsedicts_of_solver_logic"
          ("unknown solver '" ^ solver ^ "'")
      val _ =
        if solver = "Z3" andalso String.isPrefix "HO_" logic then
          raise ERR "parsedicts_of_solver_logic"
            ("logic '" ^ logic ^ "' is a cvc5-only HO_* logic; use its " ^
             "base logic or ALL for Z3")
        else ()
      val base = parsedicts_of_logic logic
      fun add ({solver = target, logic = name, dictionaries}, current) =
        if solver = target andalso logic = name then
          extend_dicts current dictionaries
        else current
      val dictionaries =
        List.foldl add base (!dialect_dictionary_registrations)
    in
      if solver = "cvc5" andalso
         Option.isSome (strip_finite_set_suffix logic) then
        extend_dicts dictionaries
          (CVC5_Set.tydict, CVC5_Set.first_order_tmdict)
      else
        dictionaries
    end

  (* The neutral reader also accepts this historical input spelling. *)
  val neutral_term_aliases = [("set.intersect", "set.inter")]

  fun neutral_term_spelling terms name =
    case List.find (fn (alias, _) => alias = name) neutral_term_aliases of
      SOME (_, canonical) =>
        if Option.isSome (Redblackmap.peek (terms, name)) then canonical
        else name
    | NONE => name

  (* The source parser is intentionally usable without a solver target for
     corpus/typecheck inspection.  Such a caller gets the union of the two
     non-conflicting dialect dictionaries; solver-facing callers must use the
     selector above and therefore retain dialect rejection. *)
  fun parsedicts_of_any_solver_logic logic =
    let
      val (types, terms) =
        if String.isPrefix "HO_" logic then
          (* HO_* is cvc5-only. *)
          parsedicts_of_solver_logic "cvc5" logic
        else
          extend_dicts (parsedicts_of_solver_logic "Z3" logic)
            (parsedicts_of_solver_logic "cvc5" logic)
      fun add_alias ((alias, canonical), dict) =
        case Redblackmap.peek (terms, canonical) of
          SOME parsers => Redblackmap.insert (dict, alias, parsers)
        | NONE => dict
    in
      (types, List.foldl add_alias terms neutral_term_aliases)
    end

  val set_dialect_logics = ["ALL", "HO_ALL"]
  val seq_dialect_logics =
    ["QF_S", "S", "QF_SLIA", "SLIA", "QF_SNIA", "SNIA", "ALL",
     "HO_ALL", "HO_QF_S", "HO_S", "HO_QF_SLIA", "HO_SLIA",
     "HO_QF_SNIA", "HO_SNIA"]

  local
    fun register solver logics dictionaries =
      List.app (fn logic => register_dialect_dictionary
        {solver = solver, logic = logic, dictionaries = dictionaries}) logics
    val sequences = (Seq_Extensions.tydict, Seq_Extensions.tmdict)
  in
    val _ = register "Z3" set_dialect_logics (Z3_Set.tydict, Z3_Set.tmdict)
    val _ = register "Z3" seq_dialect_logics sequences
    val _ = register "Z3" seq_dialect_logics (Z3_Seq.tydict, Z3_Seq.tmdict)
    val _ = register "cvc5" seq_dialect_logics sequences
    val _ = register "cvc5" seq_dialect_logics
      (CVC5_Seq.tydict, CVC5_Seq.tmdict)
  end

  (* cvc5 accepts higher-order Set and Bag operations only under HO_ALL. *)
  val _ = List.app (fn (logic, set_terms, bag_terms) =>
    (register_dialect_dictionary {
       solver = "cvc5", logic = logic,
       dictionaries = (CVC5_Set.tydict, set_terms)};
     register_dialect_dictionary {
       solver = "cvc5", logic = logic,
       dictionaries = (CVC5_Bag.tydict, bag_terms)}))
    [("ALL", CVC5_Set.first_order_tmdict, CVC5_Bag.first_order_tmdict),
     ("HO_ALL", CVC5_Set.tmdict, CVC5_Bag.tmdict)]

  val _ = default_dialect_dictionary_registrations :=
    !dialect_dictionary_registrations

end  (* local *)

end
