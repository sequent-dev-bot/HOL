(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtLib_ResidualNum :> SmtLib_ResidualNum =
struct
  open Conv

  val image_rules =
    let
      fun index th =
        let
          val lhs =
            boolSyntax.lhs (#2 (boolSyntax.strip_forall (Thm.concl th)))
          val (head, _) = boolSyntax.strip_comb (intSyntax.dest_injected lhs)
        in (head, REWR_CONV th) end
    in List.map index SmtLib_NumericStock.residual_image_rewrites end

  val square = numSyntax.mk_numeral (Arbnum.fromInt 2)
  val cube = numSyntax.mk_numeral (Arbnum.fromInt 3)
  val power_image = REWR_CONV (GSYM integerTheory.INT_EXP)
  val square_image = Conv.THENC (power_image, REWR_CONV HolSmtTheory.INT_EXP_2)
  val cube_image = Conv.THENC (power_image, REWR_CONV HolSmtTheory.INT_EXP_3)
  val conditional_image = REWR_CONV int_arithTheory.INT_NUM_COND

  fun image_rule tm =
    if numSyntax.is_exp tm then
      let val (_, exponent) = numSyntax.dest_exp tm in
        if Term.aconv exponent square then SOME square_image
        else if Term.aconv exponent cube then SOME cube_image
        else NONE
      end
    else if Term.is_comb tm andalso Term.is_comb (Term.rator tm) then
      let val head = Term.rator (Term.rator tm)
      in
        Option.map #2 (List.find (fn (op_tm, _) =>
          Library.same_const op_tm head) image_rules)
      end
    else NONE

  fun descend conv tm =
    if Term.is_comb tm then COMB_CONV conv tm
    else if Term.is_abs tm then ABS_CONV conv tm
    else raise UNCHANGED

  fun new_memo () =
    SmtPointerTable.new
      {hint = SmtReplayImport.pointer_code 4, initial = 31, plateau = 4093}

  fun num_cond tm =
    boolSyntax.is_cond tm andalso
    Type.compare (Term.type_of tm, numSyntax.num) = EQUAL

  (* Give the integer image one outer branch when a source operand is
     conditional. This leaves arithmetic inside each branch. *)
  fun lift_conditional_operand tm =
    let
      val (operator, right) = Term.dest_comb tm
      val left = Term.rand operator
    in
      if num_cond right andalso not (num_cond left) then
        SOME (REWR_CONV boolTheory.COND_RAND)
      else if num_cond left andalso not (num_cond right) then
        SOME (Conv.THENC (RATOR_CONV (REWR_CONV boolTheory.COND_RAND),
                          REWR_CONV boolTheory.COND_RATOR))
      else NONE
    end

  fun round_trip tm = Thm.SYM (Thm.SPEC tm integerTheory.NUM_OF_INT)

  exception BoundArithmetic

  fun for_query {preserve_bound_arith, include_ranges, bag_count, string_to_smt}
      {assumptions, arguments, casts=cast_operands, lengths=length_views} =
    let
      fun supported tm = Option.isSome (image_rule tm)

      fun in_value_branch memo test tm =
        SmtPointerTable.memo memo tm (fn () =>
          if num_cond tm then
            let val (_, yes, no) = boolSyntax.dest_cond tm
            in in_value_branch memo test yes orelse
               in_value_branch memo test no end
          else test tm)

      val has_arithmetic = in_value_branch (new_memo ()) supported
      val active = List.exists (has_arithmetic o #source) arguments

      fun has_length_view tm =
        not (HOLset.isEmpty length_views) andalso stringSyntax.is_strlen tm
        andalso
          HOLset.member (length_views, boolSyntax.rhs (Thm.concl
            (string_to_smt (intSyntax.mk_injected tm))))

      fun candidate tm =
        supported tm orelse numSyntax.is_numeral tm orelse
        intSyntax.is_Num tm orelse has_length_view tm orelse
        (HOLset.member (cast_operands, tm) andalso not (bag_count tm))

      val has_candidate = in_value_branch (new_memo ()) candidate

      val existing = HOLset.addList (Term.empty_tmset, assumptions)
      val universal = Thm.concl integerTheory.INT_POS
      val add_ranges = include_ranges andalso
        not (HOLset.member (existing, universal))

      (* The transfer can introduce Num i together with 0 <= i. *)
      fun redundant_num_image arg =
        intSyntax.is_Num arg andalso
        not (HOLset.member (cast_operands, arg)) andalso
        HOLset.member (existing,
          intSyntax.mk_leq (intSyntax.zero_tm, intSyntax.dest_Num arg))

      fun enclosing_vars bound tm =
        if null bound then [] else
          let val free = Term.FVL [tm] Term.empty_tmset
          in List.filter (fn v => HOLset.member (free, v)) bound end
    in
      if not active then []
      else
        let
          val image_memo = new_memo ()
          val num_image =
            Conv.THENC (REWR_CONV integerTheory.Num_EQ_ABS,
                   REWR_CONV integerTheory.INT_ABS)

          fun image tm = SmtPointerTable.memo image_memo tm (fn () =>
            let val cast = intSyntax.mk_injected tm in
              if num_cond tm then
                Conv.THENC (conditional_image, BINOP_CONV lower_casts) cast
              else case image_rule tm of
                SOME rule =>
                  let val lift = lift_conditional_operand tm
                      val first = case lift of
                         SOME conv => RAND_CONV conv
                       | NONE => rule
                  in Conv.THENC (first, lower_casts) cast end
              | NONE =>
                  if intSyntax.is_Num tm then num_image cast
                  else Thm.REFL cast
            end)
          and lower_casts tm =
            if intSyntax.is_injected tm then image (intSyntax.dest_injected tm)
            else if boolSyntax.is_cond tm then BINOP_CONV lower_casts tm
            else descend lower_casts tm

          fun add_fact bound th (seen, facts) =
            let
              val conclusion = Thm.concl th
              val closed = Thm.GENL (enclosing_vars bound conclusion) th
              val key = Thm.concl closed
            in
              if HOLset.member (seen, key) then (seen, facts)
              else (HOLset.add (seen, key), closed :: facts)
            end

          fun add_image bound arg eq found =
            add_fact bound
              (Thm.TRANS (round_trip arg) (Thm.AP_TERM intSyntax.Num_tm eq))
              found

          (* The conversion removes casts of Num operands from the image.
             Relate those operands to the image before looking for casts
             that remain. *)
          fun add_num_images bound arg facts =
            let
              val seen = new_memo ()
              fun visit (tm, found) =
                if not (SmtPointerTable.mark seen tm) then found
                else if intSyntax.is_Num tm then
                  add_image bound tm (image tm) found
                else if num_cond tm then
                  let val (_, yes, no) = boolSyntax.dest_cond tm
                  in visit (no, visit (yes, found)) end
                else if supported tm then
                  List.foldl visit found (#2 (boolSyntax.strip_comb tm))
                else found
            in visit (arg, facts) end

          fun add_leaf bound operand facts =
            if numSyntax.is_numeral operand then facts
            else
              let
                val facts =
                  if bag_count operand then facts
                  else add_fact bound (round_trip operand) facts
              in
                if add_ranges then
                  add_fact bound (Thm.SPEC operand integerTheory.INT_POS) facts
                else facts
              end

          (* Integer imaging exposes casts at the leaves of the arithmetic
             value. The guard's existing casts come from its emitted document. *)
          fun add_value_leaves bound operand facts =
            if intSyntax.is_Num operand then facts
            else if num_cond operand then
              let val (_, yes, no) = boolSyntax.dest_cond operand
              in add_value_leaves bound no (add_value_leaves bound yes facts)
              end
            else if supported operand then
              List.foldl (fn (t, acc) => add_value_leaves bound t acc)
                facts (#2 (boolSyntax.strip_comb operand))
            else add_leaf bound operand facts

          fun add_argument ({source,bound,casts}, facts) =
            if not (has_candidate source) then facts
            else
              let
                fun select arg found =
                  if num_cond arg then
                    let val (_, yes, no) = boolSyntax.dest_cond arg
                    in select no (select yes found) end
                  else if not (candidate arg) then found
                  else
                    let val enclosing = enclosing_vars bound arg in
                      if preserve_bound_arith andalso not (null enclosing) then
                        if supported arg then raise BoundArithmetic else found
                      else if null enclosing andalso redundant_num_image arg
                      then found
                      else add_value_leaves enclosing arg
                        (add_num_images enclosing arg
                          (add_image enclosing arg (image arg) found))
                    end
                fun add_visible ((operand,scope), found) =
                  if preserve_bound_arith andalso
                     not (null (enclosing_vars scope operand)) then found
                  else add_leaf scope operand found
              in List.foldl add_visible (select source facts) (casts ()) end

          val (_, facts) =
            List.foldl add_argument (existing, []) arguments
          val facts =
            if List.exists (Term.aconv universal o Thm.concl) facts then
              let
                val body = #2 (boolSyntax.strip_forall universal)
                fun keep th =
                  Term.aconv universal (Thm.concl th) orelse
                  not (Lib.can (Term.match_term body)
                    (#2 (boolSyntax.strip_forall (Thm.concl th))))
              in List.filter keep facts end
            else facts
        in List.rev facts end
    end
    handle BoundArithmetic => []
         | failure as Feedback.HOL_ERR error =>
             if SmtResource.is_limit error andalso
                Feedback.top_function_of error = "term_children" then []
             else raise failure
end
