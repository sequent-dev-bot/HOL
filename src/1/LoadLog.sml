structure LoadLog :> LoadLog =
struct

type 'a t = 'a list Symtab.table Context.Data.slot

fun new name =
    let val log = Context.Data.new {name = name, empty = Symtab.empty,
                                    pp = fn _ => "<" ^ name ^ ">"}
    in
      Portable.at_module_run (Context.Data.modify log o Symtab.delete_safe);
      log
    end

fun add log m x = Context.Data.modify log (Symtab.cons_list (m, x))

fun loading log x =
    case Portable.loading_module () of
        NONE => ()
      | SOME m => add log m x

fun entries log ms =
    let val table = Context.Data.get log (Context.snapshot())
    in
      List.concat (map (List.rev o Symtab.lookup_list table) ms)
    end

local
  val replaying : bool ThreadLocal.t = ThreadLocal.new ()
  fun get () = getOpt (ThreadLocal.get replaying, false)
  fun set b = ThreadLocal.set (replaying, b)
in
  fun outside_replay f x =
      if get () then
        raise Feedback.mk_HOL_ERR "LoadLog" "outside_replay"
              "a library's update reads or writes the simpset or the compset \
              \while a script's own is made from it"
      else f x
  fun replay f =
      outside_replay (Portable.genwith_flag ({get = get, set = set}, true) f)
end

end
