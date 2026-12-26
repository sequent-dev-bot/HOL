Theory dtSimpReads
Ancestors
  dtBase
Libs
  dtCheck

(* declaring a library whose simpset update reads what is loaded fails *)
local open dtSimpReadsLib in end
val _ = dtCheck.holds "dtSimpReadsLib was accepted"
          (not (can (DeclaredTables.set_from_declarations ["dtBase"])
                    ["dtSimpReadsLib"]))
