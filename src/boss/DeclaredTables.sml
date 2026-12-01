structure DeclaredTables :> DeclaredTables =
struct

open HolKernel

val ERR = mk_HOL_ERR "DeclaredTables"

val every_library_reexports = ref false

local
  val reexports_slot : string list Symtab.table Context.Data.slot =
      Context.Data.new {name = "DeclaredTables.reexports",
                        empty = Symtab.empty,
                        pp = fn _ => "<DeclaredTables.reexports>"}
in
  fun reexports_of lib =
      Symtab.lookup_list
        (Context.Data.get reexports_slot (Context.snapshot())) lib
  fun reexport libs =
      case Portable.loading_library () of
          NONE => raise ERR "reexport" "called outside a library's load"
        | SOME lib =>
            let fun add (l, t) = Symtab.insert_list Portable.equal (lib, l) t
            in
              Context.Data.modify reexports_slot (fn t => foldl add t libs)
            end
end

(* The closure of a set of modules under a successor function *)
fun closure next seeds =
    let
      fun recurse seen [] = seen
        | recurse seen (m :: ms) =
            if HOLset.member (seen, m) then recurse seen ms
            else recurse (HOLset.add (seen, m)) (next m @ ms)
    in
      recurse (HOLset.empty String.compare) seeds
    end

fun reexport_loaded () =
    case Portable.loading_library () of
        NONE => raise ERR "reexport_loaded" "called outside a library's load"
      | SOME lib =>
          reexport (HOLset.listItems
                      (closure Portable.module_deps (Portable.module_deps lib)))

fun is_theory_module m = String.isSuffix "Theory" m

fun visible_libraries ancestors libs =
    let
      val ancestry = computeLib.ancestry_order ancestors
      val ancestor_mldeps =
          List.concat
            (map (fn thy => List.filter (not o is_theory_module)
                                        (Portable.module_deps (thy ^ "Theory")))
                 ancestry)
      fun next lib =
          if !every_library_reexports then
            reexports_of lib @ Portable.module_deps lib
          else reexports_of lib
    in
      HOLset.listItems (closure next (libs @ ancestor_mldeps))
    end

fun set_from_declarations ancestors libs =
    let
      val visible = visible_libraries ancestors libs
      fun from_visible (lib, _) = Lib.mem lib visible
      val simp_updates =
          List.filter from_visible (BasicProvers.library_simp_updates ())
      val compset_updates =
          List.filter from_visible (computeLib.library_compset_updates ())
      val tybase_rewrites =
          case TypeBase.merge_typebases ancestors of
              NONE => I
            | SOME tyb => BasicProvers.augment_with_typebase tyb
      val ss = BasicProvers.merge_simpsets ancestors |> tybase_rewrites
      val ss = foldl (fn ((_, f), ss) => f ss) ss simp_updates
      val cs = foldl (fn ((_, f), cs) => f cs)
                     (computeLib.compset_of_ancestry ancestors)
                     compset_updates
    in
      BasicProvers.record_simpset_parents ancestors;
      TypeBase.record_parents ancestors;
      computeLib.record_compset_parents ancestors;
      BasicProvers.temp_setsimpset ss;
      computeLib.put_compset cs
    end

end
