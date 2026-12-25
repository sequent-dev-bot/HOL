fun check name ok =
  if ok then print (name ^ ": OK\n")
  else (print (name ^ ": FAILED\n"); OS.Process.exit OS.Process.failure)

val files = ref ([] : string list)
fun temp () =
  let val base = OS.FileSys.tmpName ()
      val file = base ^ ".pft"
      val () = if OS.FileSys.access(base, []) then
                 OS.FileSys.remove base else ()
  in files := file :: !files; file end
fun bytes file =
  let val ins = BinIO.openIn file
  in BinIO.inputAll ins before BinIO.closeIn ins end
fun output ruleset =
  let val file = temp ()
  in (file, PFTWriter.openOut {file=file,version="0.1.0",ruleset=ruleset}) end
fun finish out = PFTWriter.closeOut out
  {n_ty=4,n_tm=4,n_th=32}
(* The optional native merger must write the same bytes. Only an explicit
   `Holmake pft-merge` builds it, so it can be missing or out of date. *)
val native = OS.Path.concat(OS.FileSys.getDir(), "pft-merge")
val have_native =
  OS.FileSys.access(native, [OS.FileSys.A_EXEC]) andalso
  (Time.>=(OS.FileSys.modTime native, OS.FileSys.modTime (native ^ ".c"))
   orelse
   (print "pft-merge is older than pft-merge.c: not compared\n"; false))
fun check_native ruleset inputs targets save_defs expected =
  let val file = temp ()
      fun target (PFTMerge.ThyThm(thy,name,_)) = ["--target",thy ^ "$" ^ name]
        | target (PFTMerge.ThyAll(thy,_)) = ["--all",thy]
      fun quote arg = "'" ^ arg ^ "'"
      val status = OS.Process.system (String.concatWith " " (map quote
        ([native,"--ruleset",ruleset,"--output",file] @
         List.concat (map (fn input => ["--input",input]) inputs) @
         List.concat (map target targets) @
         (if save_defs then ["--save-defs"] else []))))
  in check "native merger writes the same bytes"
       (OS.Process.isSuccess status andalso bytes file = bytes expected) end
fun saves_defs (PFTMerge.ThyThm(_,_,save_defs)) = save_defs
  | saves_defs (PFTMerge.ThyAll(_,save_defs)) = save_defs
fun merged ruleset inputs targets =
  let val file = temp ()
      val () = PFTMerge.merge
        {inputs=inputs,targets=targets,output=file,binary=true}
      val save_defs = List.exists saves_defs targets
      (* --save-defs covers every target of a command *)
      val expressible = not save_defs orelse List.all saves_defs targets
  in if have_native andalso expressible then
       check_native ruleset inputs targets save_defs file
     else ();
     file end
fun merge_test name f = check name (f ())
val names = ref ([] : string list)
val fh : PFTReader.format_handler =
  {tyvar=fn _ => (),tyop=fn _ => (),var=fn _ => (),const=fn _ => (),
   comb=fn _ => (),abs=fn _ => (),new_type=fn _ => (),
   new_const=fn (name,_) => names := name :: !names,
   axiom=fn _ => (),save=fn (name,_) => names := name :: !names,
   load=fn _ => raise Fail "unresolved LOAD",
   del=fn _ => (),
   del_range=fn _ => ()}
fun read_commands file command =
  let val {ruleset,...} = PFTReader.read_header {file=file,binary=true}
      val descs = PFTOpcodes.descs_for_ruleset ruleset
  in ignore (PFTReader.read {file=file,binary=true,format_handler=fh,
       ruleset_handler=fn opc => fn sr =>
         let val desc = PFTOpcodes.lookup_desc descs opc
             val id = if null (#results desc) then 0 else #readVarint sr ()
         in command (opc,id,PFTReader.read_raw_args desc sr) end})
  end
(* CONJ uses its connective through the kernel cache, not a term ID. *)
val (conj,out) = output "hol4"
val () = PFTWriter.tyop out 0 "min$bool" []
val () = PFTWriter.tyop out 1 "min$fun" [0,0]
val () = PFTWriter.tyop out 2 "min$fun" [0,1]
val () = PFTWriter.new_const out "bool$/\\" 2
val () = PFTWriter.var out 0 "p" 0
val () = PFTWriter.HOL4.assume out 0 0
val () = PFTWriter.HOL4.conj out 1 0 0
val () = PFTWriter.save out "conj$RESULT" 1
val () = finish out
val () = names := []
val () = read_commands (merged "hol4" [conj] [PFTMerge.ThyAll("conj",false)])
                      (fn _ => ())
val () = check "merge retains the implicit conjunction declaration"
               (List.exists (fn name => name = "bool$/\\") (!names))

fun preserves_alias options =
  let val alias = temp ()
      val original = bytes conj
      val () = if OS.FileSys.access(alias, []) then
                 OS.FileSys.remove alias else ()
      val () = if OS.Process.isSuccess
        (Systeml.systeml (["ln"] @ options @ [conj,alias])) then ()
        else raise Fail "could not create input alias"
      val rejected =
        ((PFTMerge.merge {inputs=[conj],
            targets=[PFTMerge.ThyAll("conj",false)],output=alias,binary=true};
          false) handle Fail _ => true)
  in rejected andalso bytes conj = original andalso bytes alias = original end
val () = merge_test "merge preserves input aliased by its output"
  (fn () => preserves_alias ["-s"] andalso preserves_alias [])

(* A later SAVE must not change what an earlier LOAD imported. *)
val (rebind,out) = output "hol4"
val () = PFTWriter.tyop out 0 "min$bool" []
val () = PFTWriter.var out 0 "p" 0
val () = PFTWriter.HOL4.assume out 0 0
val () = PFTWriter.save out "rebind$X" 0
val () = PFTWriter.load out 1 "rebind$X"
val () = PFTWriter.save out "rebind$X" 1
val () = PFTWriter.save out "rebind$RESULT" 1
val () = finish out
val () = names := []
val () = read_commands
  (merged "hol4" [rebind] [PFTMerge.ThyThm("rebind","RESULT",false)])
  (fn _ => ())
val () = check "merge keeps the preceding SAVE binding"
  (List.exists (fn name => name = "rebind$RESULT") (!names))

(* Independent definitions with different per-target SAVE settings. *)
val (defs,out) = output "hol4"
val () = PFTWriter.tyop out 0 "min$bool" []
val () = PFTWriter.tyop out 1 "min$fun" [0,0]
val () = PFTWriter.tyop out 2 "min$fun" [1,0]
val () = PFTWriter.tyop out 3 "min$fun" [1,2]
val () = PFTWriter.const out 0 "min$=" 3
val () = PFTWriter.var out 1 "x" 0
val () = PFTWriter.abs out 2 1 1
val () = List.app (fn (base,th,name) =>
  (PFTWriter.var out base name 1;
   PFTWriter.comb out (base+1) 0 base;
   PFTWriter.comb out (base+2) (base+1) 2;
   PFTWriter.HOL4.assume out th (base+2);
   PFTWriter.HOL4.def_spec_gen out (th+1) th ["defs$" ^ name]))
  [(3,0,"a"),(6,2,"b")]
val () = PFTWriter.save out "defs$A" 1
val () = PFTWriter.save out "defs$B" 3
val () = PFTWriter.closeOut out {n_ty=4,n_tm=9,n_th=4}
val () = names := []
val () = read_commands (merged "hol4" [defs]
  [PFTMerge.ThyThm("defs","A",true),PFTMerge.ThyThm("defs","B",false)])
  (fn _ => ())
val () = check "merge saves only the flagged target's definitions"
  (length (List.filter (String.isPrefix "def:") (!names)) = 1)
val () = names := []
val () = read_commands (merged "hol4" [defs] [PFTMerge.ThyAll("defs",true)])
                       (fn _ => ())
val () = check "merge saves every target's definitions"
  (length (List.filter (String.isPrefix "def:") (!names)) = 2)

(* A type definition's two theorems keep adjacent IDs. When it is reached
   0, 3 and 4 are free, so the lowest free ID has no free neighbour. *)
val (tydef,out) = output "candle"
val () = PFTWriter.tyop out 0 "bool" []
val () = PFTWriter.var out 0 "p" 0
val () = List.app (fn th => PFTWriter.Candle.refl out th 0) [0,1,2,3]
val () = PFTWriter.Candle.trans out 4 2 3
val () = PFTWriter.Candle.trans out 5 4 0
val () = PFTWriter.Candle.new_type_definition out 6 1 "t" "abs" "rep"
val () = PFTWriter.Candle.trans out 8 5 6
val () = PFTWriter.Candle.trans out 9 8 7
val () = PFTWriter.save out "tydef$RESULT" 9
val () = finish out
val ids = ref ([] : int list)
val () = read_commands
  (merged "candle" [tydef] [PFTMerge.ThyThm("tydef","RESULT",false)])
  (fn (0x31,id,_) => ids := id :: !ids | _ => ())
val () = check "merge keeps a type definition's results adjacent" (!ids = [3])
val () = List.app OS.FileSys.remove (!files)
