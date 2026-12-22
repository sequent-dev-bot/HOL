structure SmtLib_RawNumAnalysis :> SmtLib_RawNumAnalysis =
struct
  fun collect_terms
      {is_bag, is_integer_coercion, is_num_head, is_bag_card_head} roots =
    let
      val numbers = ref (Redblackset.empty Term.compare)
      val branches = Array.array (127, [])
      fun cached numeric term compute =
        let
          val index = SmtReplayImport.pointer_bucket 1
            (Array.length branches) term
          fun matches (saved, context) = context = numeric andalso
            Portable.pointer_eq (saved, term)
        in
          if List.exists matches (Array.sub (branches, index)) then ()
          else
            let
              val _ = compute ()
              val entries = case Array.sub (branches, index) of
                  first :: second :: third :: _ => [first,second,third]
                | rest => rest
              (* A completed visit only adds markers to the query-wide set.
                 Keep collisions bounded even on identical-looking branches. *)
            in Array.update (branches,index,(term,numeric)::entries) end
        end

      fun is_num ty = Type.compare (ty, numSyntax.num) = EQUAL
      fun compound term = Term.is_comb term orelse Term.is_abs term
      fun is_unary_num_application term =
        Term.is_comb term andalso is_num_head (Term.rator term)

      fun visit numeric term =
        if Term.is_abs term then
          cached numeric term (fn () =>
            let val (_,range) = Type.dom_rng (Term.type_of term)
            in visit (not (is_bag term) andalso is_num range) (Term.body term)
            end)
        else if Term.is_comb term then
          let
            val (rator,rand) = Term.dest_comb term
            fun descend () =
              let
                val (domain,_) = Type.dom_rng (Term.type_of rator)
                val numeric_arg = is_num domain andalso
                  (not (is_integer_coercion rator) orelse
                   is_unary_num_application rand)
              in
                visit false rator;
                visit numeric_arg rand;
                if numeric andalso (is_num_head rator orelse
                   is_bag_card_head rator orelse is_bag rator) then
                  numbers := Redblackset.add (!numbers,term)
                else ()
              end
          in
            (* Only forks can revisit both sides of a shared subterm. *)
            if Term.is_comb rator andalso compound rand andalso
               compound (Term.rand rator) then cached numeric term descend
            else descend ()
          end
        else ()
    in
      List.app (visit false) roots;
      !numbers
    end
end
