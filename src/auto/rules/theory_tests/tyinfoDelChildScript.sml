Theory tyinfoDelChild
Ancestors
  tyinfoDelBase
Libs
  clasetLib

fun fail message = raise Fail ("claset TypeBase removal test: " ^ message)

val stem = "__claset_tyinfo_tyinfoDelBase_tyinfo_del_"

(* This loads the parent before forcing the claset and checks that the
   parent recorded no removal.  A recorded removal of such a name would be
   qualified to "thy$name", which names no TypeBase-derived rule;
   ../selftest.sml replays one before and after the first demand. *)
val _ =
  case Theory.LoadableThyData.segment_data_string
         {thy = "tyinfoDelBase", thydataty = "claset.deltas"} of
      NONE => ()
    | SOME data =>
        if String.isSubstring stem data then
          fail "a refused removal was recorded as a delta"
        else ()

val cs = the_claset ()

val _ =
  if not (List.exists (fn (_, (name, _)) => name = stem ^ "inject_0_intro")
            (rules_of cs))
  then fail "the injectivity rule is missing"
  else if not (List.exists
                 (fn {name, ...} => String.isPrefix (stem ^ "distinct_") name)
                 (aesop_hyp_rules_measured listUtil.no_checkpoint cs
                    {q = ``TyinfoDelA = TyinfoDelB b``,
                     qvars = Term.empty_tmset, flexible_type = K true}))
  then fail "the distinctness handle is missing"
  else ()
