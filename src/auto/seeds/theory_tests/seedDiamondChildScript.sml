Theory seedDiamondChild
Ancestors
  seedDiamondLeft seedDiamondRight
Libs
  clasimpLib

fun fail message = raise Fail ("seed diamond merge: " ^ message)

val matching =
  List.filter
    (fn (_, (name, _)) =>
      String.isSubstring "pairAutoSeed$CURRY_AUTO_IFF" name)
    (clasetLib.rules_of (clasetLib.the_claset ()))

fun duplicate [] = false
  | duplicate ((spec : clasetRules.rulespec, (_, thm)) :: rest) =
      List.exists
        (fn (other_spec : clasetRules.rulespec, (_, other_thm)) =>
          #kind spec = #kind other_spec andalso
          aconv (concl thm) (concl other_thm))
        rest orelse duplicate rest

val _ =
  if null matching then fail "merged ancestry lost the pair iff rules"
  else if duplicate matching then fail "diamond ancestry duplicated a rule"
  else ()
