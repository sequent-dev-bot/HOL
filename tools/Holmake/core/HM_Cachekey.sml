structure HM_Cachekey :> HM_Cachekey =
struct

datatype rebuild_strategy = datatype HM_Cachekey_dtype.rebuild_strategy

datatype compute_result =
         Key of string
       | Missing of {name : string, path : string} list
       | Unavailable of {reason : string, startup : bool}

open Holmake_tools
structure FileSys = HOLFileSys

fun dep_to_hashable dep =
    let open hm_target HOLFS_dtype
    in
      case filepart dep of
          DAT _        => SOME dep
        | SML _        => SOME dep
        | SIG _        => SOME dep
        | ART _        => SOME dep
        | UO (Theory s) => SOME (setFile (DAT s) dep)
        | UI (Theory s) => SOME (setFile (DAT s) dep)
        | _            => NONE
    end

fun toFSpath s =
    case HFS_NameMunge.HOLtoFS s of
        NONE => s
      | SOME {fullfile, ...} => fullfile

(* If this is a .dat for a theory whose .uo/.ui has been symlinked into
   sigobj, the .dat may not live next to the symlink.  Resolve the .uo
   symlink and look for the .dat in that directory. *)
fun resolve_dat_path dep holpath =
    let open hm_target HOLFS_dtype
        val fspath = toFSpath holpath
    in
      if OS.FileSys.access (fspath, []) then fspath
      else
        case filepart dep of
            DAT s =>
              (let
                 val uoname = fromFile (UO (Theory s))
                 val dir = OS.Path.dir holpath
                 val uo_path =
                     if dir = "" then uoname
                     else OS.Path.concat (dir, uoname)
                 val uo_fspath = toFSpath uo_path
                 val real_uo = OS.FileSys.realPath uo_fspath
                 val real_dir = OS.Path.dir real_uo
                 val dat_name = fromFile (DAT s)
               in
                 OS.Path.concat (real_dir, dat_name)
               end handle OS.SysErr _ => fspath)
          | _ => fspath
    end

datatype load_input = Tag of string | Source of {startup : bool, dep : dep}

type missing_input = {name : string, path : string}

exception Unreadable of missing_input
exception UnreadableStartup of missing_input
exception StartupScript of string

fun source_content dep =
    case hm_target.filepart dep of
        SML (Theory s) => hm_target.setFile (DAT s) dep
      | SIG (Theory s) => hm_target.setFile (DAT s) dep
      | _ => dep

fun readable_content startup dep =
    let
      (* Bind each generated source to its own theory data. *)
      val content = source_content dep
      val path = resolve_dat_path content (tgt_toString content)
    in
      if OS.FileSys.access (path, [OS.FileSys.A_READ]) then (content, path)
      else
        let val missing = {name = fromFile (hm_target.filepart content),
                           path = path}
        in
          raise (if startup then UnreadableStartup missing
                 else Unreadable missing)
        end
    end

(* The loader visits .ui before .uo, and may skip a module by name.
   Keep each ordered record, including references to modules already
   visited. A saved heap can skip a module and its children at runtime. *)
fun load_inputs {script, interface, modules, startup, load_path, preloaded} =
    let
      val inputs = ref []
      fun emit s = inputs := Tag s :: !inputs
      val seen = ref (Binarymap.mkDict (lex_compare String.compare))
      val available = ref (Binaryset.empty String.compare)
      val preloaded = Binaryset.addList (Binaryset.empty String.compare,
                                          preloaded)
      val resolve = memoise String.compare (fn file =>
          Option.map OS.Path.mkCanonical
            (List.find (fn p => FileSys.access (p, []))
               (map (fn d => OS.Path.mkAbsolute {path = file, relativeTo = d})
                    load_path)))
      val read_record = memoise String.compare (fn path =>
          let val stream = FileSys.openIn path
              val text = FileSys.inputAll stream
                         handle e => (FileSys.closeIn stream; raise e)
              val _ = FileSys.closeIn stream
          in String.tokens (fn c => c = #"\n") text end
          handle IO.Io _ =>
            raise Unreadable {name = OS.Path.file path, path = path})
      fun source p = hm_target.filestr_to_tgt (holpathdb.subst_pathvars p)
      val module_paths = memoise String.compare
          (fn path => (resolve (path ^ ".ui"), resolve (path ^ ".uo")))
      fun missing_module path ui =
          let val file = path ^ (if isSome ui then ".uo" else ".ui")
          in raise Unreadable {name = OS.Path.file file, path = file} end
      fun read_entries use load path =
          List.app (fn entry =>
              case OS.Path.ext entry of
                  SOME "sig" => use (source entry)
                | SOME "sml" => use (source entry)
                | _ => load entry) (read_record path)
      fun record startup path =
          let
            fun use dep =
                (* Check startup even if no key can be computed. *)
                (if startup then ignore (readable_content true dep) else ();
                 inputs := Source {startup = startup, dep = dep} :: !inputs)
          in
            emit "record";
            read_entries use (visit startup) path;
            emit "end"
          end
      and visit startup path =
          let
            val path = holpathdb.subst_pathvars path
            val name = OS.Path.file path
          in
            if name = script then
              if startup then raise StartupScript script else ()
            else if Binaryset.member (preloaded, name) then ()
            else
              case module_paths path of
                  (SOME ui, SOME uo) =>
                    let val key = [name, ui, uo]
                    in
                      case Binarymap.peek (!seen, key) of
                          SOME i => (emit "ref"; emit (Int.toString i))
                        | NONE =>
                          (seen := Binarymap.insert
                                     (!seen, key, Binarymap.numItems (!seen));
                           available := Binaryset.add (!available, name);
                           emit "module"; emit name;
                           record startup ui; record startup uo)
                    end
                | (ui, _) =>
                    (* A manifest can repeat a name at a path without object
                       files, such as a local Table after the one in sigobj. *)
                    if Binaryset.member (!available, name) then
                      (emit "unavailable"; emit name)
                    else missing_module path ui
          end
      val _ = List.app (visit true) startup
                  handle Unreadable missing => raise UnreadableStartup missing
      val _ = if isSome interface then () else emit "absent"
      val _ = (Option.app (record false) interface;
               List.app (visit false) modules)

    in
      rev (!inputs)
    end

datatype parent_input = Single of string * string | Competing of string list

val empty_parents : (string, parent_input) Binarymap.dict =
    Binarymap.mkDict String.compare

fun add_parent thy path hash parents =
    case Binarymap.peek (parents, thy) of
        NONE => Binarymap.insert (parents, thy, Single (path, hash))
      | SOME (Single (previous, digest)) =>
          if digest = hash then parents
          else Binarymap.insert (parents, thy, Competing [previous, path])
      | SOME (Competing paths) =>
          if List.exists (fn p => p = path) paths then parents
          else Binarymap.insert (parents, thy, Competing (path :: paths))

fun compute g raw_deps ordered =
    let
      val deps0 =
          let
            (* Stop walking at theory nodes: a theory's .dat content
               (what gets hashed) already encodes the theory's
               parents transitively via the recorded parent-hash
               chain in its header, so pulling the parent theory's
               *script* into this target's hash would be wrong.
               Continue only through non-theory deps so the walk can
               cross into a library's source dir to find the theory
               parents that library brings in. *)
            val depset = ref hm_target.empty_tgtset
            val visited = ref hm_target.empty_tgtset
            fun is_theory_filepart fp =
                case fp of
                    UO (Theory _) => true
                  | UI (Theory _) => true
                  | SML (Theory _) => true
                  | SIG (Theory _) => true
                  | DAT _ => true
                  | _ => false
            fun visit d =
                if Binaryset.member (!visited, d) then ()
                else
                  (visited := Binaryset.add (!visited, d);
                   (case dep_to_hashable d of
                        SOME d' => depset := Binaryset.add (!depset, d')
                      | NONE => ());
                   if is_theory_filepart (hm_target.filepart d) then ()
                   else
                     case HM_DepGraph.target_node g d of
                         NONE => ()
                       | SOME n =>
                         (case HM_DepGraph.peeknode g n of
                              NONE => ()
                            | SOME nI =>
                              List.app (fn (_, d') => visit d')
                                       (#dependencies nI)))
            val _ = List.app visit raw_deps
          in
            map (fn dep =>
                    let val p = tgt_toString dep
                        val path = resolve_dat_path dep p
                    in
                      { dep = dep,
                        name = fromFile (hm_target.filepart dep),
                        path = path }
                    end)
                (Binaryset.listItems (!depset))
          end
      (* Drop a theory from the hash inputs if some other theory in
         the set transitively records it as a parent: the descendant's
         .dat already captures the ancestor's content via the
         recorded parent-hash chain, and hashing the ancestor as well
         only inflates the cachekey scope. *)
      val deps =
          let
            val theory_entries =
                List.mapPartial
                  (fn entry as {dep, ...} =>
                      case hm_target.filepart dep of
                          HOLFS_dtype.DAT s => SOME (s, entry)
                        | _ => NONE)
                  deps0
            val in_set : (string, {dep:hm_target.t, name:string, path:string})
                          Binarymap.dict =
                List.foldl
                  (fn ((s, e), m) => Binarymap.insert (m, s, e))
                  (Binarymap.mkDict String.compare)
                  theory_entries
            val search_dirs =
                List.foldl
                  (fn ({path, ...}, acc) =>
                      let val d = OS.Path.dir path
                      in if List.exists (fn x => x = d) acc
                         then acc else d :: acc end)
                  []
                  deps0
            val ancestor_names : string Binaryset.set ref =
                ref (Binaryset.empty String.compare)
            val visited : string Binaryset.set ref =
                ref (Binaryset.empty String.compare)
            fun walk_path path =
                List.app walk_name
                         (map #1 (HM_TheoryDat.extract_parents path))
            and walk_name pname =
                if Binaryset.member (!visited, pname) then ()
                else
                  (visited := Binaryset.add (!visited, pname);
                   ancestor_names := Binaryset.add (!ancestor_names, pname);
                   case Binarymap.peek (in_set, pname) of
                       SOME {path, ...} => walk_path path
                     | NONE =>
                       (case HM_TheoryDat.find_parent_dat
                               search_dirs pname of
                            SOME ppath => walk_path ppath
                          | NONE => ()))
            val _ = List.app (fn (_, {path, ...}) => walk_path path)
                             theory_entries
          in
            List.filter
              (fn {dep, ...} =>
                  case hm_target.filepart dep of
                      HOLFS_dtype.DAT s =>
                        not (Binaryset.member (!ancestor_names, s))
                    | _ => true)
              deps0
          end
      val missing =
          List.filter (fn {path, ...} =>
                          not (OS.FileSys.access (path, [OS.FileSys.A_READ])))
                      deps
    in
      case missing of
          _ :: _ =>
            (Missing (map (fn {name,path,...} => {name=name,path=path})
                          missing),
             g, empty_parents)
        | [] =>
          let
            (* Memoise per-dep file hashes on the graph: a shared
               parent (boolTheory.dat, optionTheory.dat, etc.) gets
               hashed once across all targets that reference it
               instead of once per target. *)
            fun hash_file dep path g =
                case HM_DepGraph.peek_file_hash g dep of
                    SOME h => (h, g)
                  | NONE =>
                    let val h = SHA1.sha1_file {filename = path}
                    in (h, HM_DepGraph.set_file_hash g dep h) end
            fun hash_one ({dep, name, path}, (acc, g)) =
                let val (h, g') = hash_file dep path g
                in ((name, h) :: acc, g') end
            val (hashed_deps_rev, g') = List.foldl hash_one ([], g) deps
            val hashed_deps = List.rev hashed_deps_rev
            val sorted_hashes =
                Listsort.sort (pair_compare (String.compare, String.compare))
                              hashed_deps
            val dep_hashes = map #2 sorted_hashes
            fun field s = Int.toString (size s) ^ ":" ^ s
            fun hash_input (Tag s, (acc, g, parents)) =
                  (field ("t" ^ s) :: acc, g, parents)
              | hash_input (Source {startup, dep}, (acc, g, parents)) =
                let
                  val file = hm_target.filepart dep
                  val (content, path) = readable_content startup dep
                  val name = fromFile file
                  val (h, g') = hash_file content path g
                  val parents =
                      case file of
                          SML (Theory thy) => add_parent thy path h parents
                        | _ => parents
                in
                  (field ("s" ^ h ^ name) :: acc, g', parents)
                end
            val (prefix, g', parents) =
                case ordered of
                    NONE => ([], g', empty_parents)
                  | SOME inputs =>
                    let
                      val (fields, g', parents) =
                          List.foldl hash_input ([], g', empty_parents) inputs
                    in
                      ("poly-load-order-v3:"
                       :: field (Int.toString (length fields))
                       :: rev fields, g', parents)
                    end
            val tmpfile = OS.FileSys.tmpName ()
            val _ = let val out = TextIO.openOut tmpfile
                    in
                      List.app (fn h => TextIO.output (out, h))
                               (prefix @ dep_hashes);
                      TextIO.closeOut out
                    end
            val key = SHA1.sha1_file {filename = tmpfile}
            val _ = OS.FileSys.remove tmpfile handle OS.SysErr _ => ()
          in
            (Key key, g', parents)
          end
    end

fun compute_for_deps g deps =
    let val (result, g', _) = compute g deps NONE
    in (result, g') end

fun compute_for_loads g {theory, startup, load_path, preloaded, compile} =
    let
      fun no_key result = ((result, fn _ => NONE), g)
      val different_inputs =
          theory ^ "Theory outputs have different build inputs"
      fun unavailable startup reason =
          no_key (Unavailable {startup = startup, reason = reason})
      fun ordered_key deps ordered =
          let
            val (result, g', parents) = compute g deps (SOME ordered)
            fun resolve thy =
                case Binarymap.peek (parents, thy) of
                    NONE => NONE
                  | SOME (Single (path, _)) => SOME (DatHeader.Artifact path)
                  | SOME (Competing paths) => SOME (DatHeader.Ambiguous paths)
          in
            ((result, resolve), g')
          end
    in
      let
        val (interface, modules) =
            case compile of
                NONE => (NONE, [])
              | SOME {deps = _, interface, modules} => (interface, modules)
        val ordered = load_inputs
            {script = theory ^ "Script", interface = interface,
             modules = modules, startup = startup, load_path = load_path,
             preloaded = preloaded}
      in
        case compile of
            NONE => unavailable false different_inputs
          | SOME {deps, interface = _, modules = _} =>
              ordered_key deps ordered
      end handle Unreadable missing =>
                   if isSome compile then no_key (Missing [missing])
                   else unavailable false different_inputs
               | UnreadableStartup {name, path} =>
                   unavailable true
                     (if isSome compile then
                        "dependency " ^ name ^ " (" ^ path ^ ") does not exist"
                      else different_inputs)
               | StartupScript script =>
                   unavailable true (script ^ " is loaded during startup")
    end

(* --------------------------------------------------------------------
   Stamp files.  For a theory-target foo, the stamp sits next to the
   .dat on disk (i.e. in the munged output directory, e.g. .hol/objs/
   under Poly/ML).  We accept the real FS path of the .dat and produce
   the real FS path of its stamp.
   -------------------------------------------------------------------- *)

fun stamp_path_for_datfile datpath =
    let val {base, ext=_} = OS.Path.splitBaseExt datpath
    in base ^ ".cachekey" end

fun read_stamp path =
    if OS.FileSys.access (path, [OS.FileSys.A_READ]) then
      let val strm = TextIO.openIn path
          val raw = TextIO.inputAll strm
          val _ = TextIO.closeIn strm
          (* strip trailing newline(s)/whitespace *)
          fun trim s =
              let val n = size s
                  fun findEnd i =
                      if i <= 0 then 0
                      else if Char.isSpace (String.sub (s, i-1)) then findEnd (i-1)
                      else i
              in String.substring (s, 0, findEnd n) end
      in SOME (trim raw) end handle _ => NONE
    else NONE

fun write_stamp path key =
    let val tmp = path ^ ".new"
        val strm = TextIO.openOut tmp
        val _ = TextIO.output (strm, key ^ "\n")
        val _ = TextIO.closeOut strm
    in
      OS.FileSys.rename {old = tmp, new = path}
    end handle _ => () (* non-fatal *)

fun remove_stamp path =
    OS.FileSys.remove path handle _ => ()

end
