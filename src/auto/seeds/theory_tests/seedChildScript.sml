Theory seedChild
Ancestors
  pairAutoSeed
Libs
  clasimpLib

fun fail message = raise Fail ("seed child visibility: " ^ message)

val _ =
  if List.exists
       (fn (_, (name, _)) =>
         String.isSubstring "pairAutoSeed$CURRY_AUTO_IFF" name)
       (clasetLib.rules_of (clasetLib.the_claset ()))
  then ()
  else fail "pair iff declaration is not visible"
