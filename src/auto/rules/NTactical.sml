structure NTactical :> NTactical =
struct

open Abbrev


type nresult = goal list * validation
type ntactic = goal -> Context.t -> nresult seq.seq
type wrapper = ntactic -> ntactic

fun LIFT tac g ctxt =
  seq.delay
    (fn () =>
       seq.result (tac g ctxt) handle Feedback.HOL_ERR _ => seq.empty)

fun DETERM ntac g ctxt =
  case seq.cases (ntac g ctxt) of
      NONE => Tactical.NO_TAC g ctxt
    | SOME (result, _) => result

val NALL_TAC : ntactic = LIFT Tactical.ALL_TAC

fun NORELSE (tac1, tac2) g ctxt =
  seq.delay
    (fn () =>
       case seq.cases (tac1 g ctxt) of
           NONE => tac2 g ctxt
         | SOME (result, rest) => seq.cons result rest)

fun NAPPEND (tac1, tac2) g ctxt =
  seq.append (seq.delay (fn () => tac1 g ctxt))
             (seq.delay (fn () => tac2 g ctxt))

fun NTRY tac = NORELSE (tac, NALL_TAC)

fun NREPEAT tac = LIFT (Tactical.REPEAT (DETERM tac))

fun NCHANGED tac g ctxt =
  seq.delay
    (fn () =>
       seq.filter
         (fn (gs, _) =>
            case gs of
                [g'] => not (boolSyntax.goal_eq g g')
              | _ => true)
         (tac g ctxt))

end
