structure dtReexpLib =
struct
(* loads dtLeakLib and passes its updates on *)
local open dtLeakLib in end
val () = DeclaredTables.reexport ["dtLeakLib"]
end
