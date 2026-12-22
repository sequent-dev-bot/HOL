structure HM_Cachekey :> HM_Cachekey =
struct

datatype rebuild_strategy = datatype HM_Cachekey_dtype.rebuild_strategy

datatype compute_result =
         Key of string
       | Missing of {name : string, path : string} list
       | Unavailable of string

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

datatype load_input = Tag of string | Source of dep | Trace of string

exception Unreadable of {name : string, path : string}

(* The loader visits .ui before .uo, and may skip a module by name.
   Keep each ordered record, including references to modules already
   visited, so the key does not depend on which modules a heap has loaded. *)
fun load_inputs track_startup proof_startup
                {script, interface, modules, load_path, preloaded,
                 heap_key, may_replay} =
    let
      val inputs = ref []
      val startup_modules = ref []
      fun emit s = inputs := Tag s :: !inputs
      val seen = ref (Binarymap.mkDict (lex_compare String.compare))
      val next = ref 0
      val search = ref NONE
      fun dirs () =
          case !search of SOME ds => ds
            | NONE => let val ds = load_path ()
                      in search := SOME ds; ds end
      fun absolute file =
          if OS.Path.isAbsolute file then [file]
          else map (fn d => OS.Path.mkAbsolute {path = file, relativeTo = d})
                   (dirs ())
      val resolve = memoise String.compare
          (fn file =>
              List.find (fn p => FileSys.access (p, [])) (absolute file))
      fun module_dep path ext resolved =
          case resolved of
              SOME p => [hm_target.filestr_to_tgt p]
            | NONE =>
                (* The referring record identifies an absolute dependency
                   even when its generated products have been removed. *)
                if OS.Path.isAbsolute path then
                  [hm_target.filestr_to_tgt (path ^ ext)]
                else []
      fun source startup p =
          let val dep = hm_target.filestr_to_tgt (holpathdb.subst_pathvars p)
          in
            (* Generated theory sources can embed a checkout path. The
               content hash below already uses their theory data. *)
            case hm_target.filepart dep of
                SML (Theory thy) =>
                  (emit (OS.Path.file p);
                   if startup then
                     inputs := Source (hm_target.setFile (DAT thy) dep) ::
                               !inputs
                   else ();
                   if may_replay then
                     let
                       val dat = toFSpath (OS.Path.base (tgt_toString dep) ^
                                          ".dat")
                       val trace = OS.Path.base dat ^ ".tr.gz"
                     in inputs := Trace trace :: !inputs end
                   else ())
              | SIG (Theory _) => emit (OS.Path.file p)
              | _ => inputs := Source dep :: !inputs
          end
      fun record startup NONE = emit "absent"
        | record startup (SOME path) =
          let
            val entries =
                let val stream = FileSys.openIn path
                    val text = FileSys.inputAll stream
                               handle e => (FileSys.closeIn stream; raise e)
                    val _ = FileSys.closeIn stream
                in String.tokens (fn c => c = #"\n") text end
                handle IO.Io _ =>
                  raise Unreadable {name = OS.Path.file path, path = path}
          in
            emit "record";
            List.app (entry startup) entries;
            emit "end"
          end
      and entry startup path =
          case OS.Path.ext path of
              SOME "sig" => source startup path
            | SOME "sml" => source startup path
            | _ => visit startup path
      and visit startup path =
          let
            val path = holpathdb.subst_pathvars path
            val name = OS.Path.file path
          in
            if name = script orelse List.exists (fn m => m = name) preloaded
            then ()
            else
              let
                val ui = resolve (path ^ ".ui")
                val uo = resolve (path ^ ".uo")
                val track_module = startup andalso track_startup
                val key = if track_module then [name]
                          else [name, getOpt (ui, ""), getOpt (uo, "")]
              in
                case Binarymap.peek (!seen, key) of
                    SOME index => (emit "ref"; emit (Int.toString index))
                  | NONE =>
                    (seen := Binarymap.insert (!seen, key, !next);
                     next := !next + 1;
                     if track_module then
                       startup_modules := module_dep path ".ui" ui @
                                          module_dep path ".uo" uo @
                                          !startup_modules
                     else ();
                     emit "module"; emit name;
                     record startup ui; record startup uo)
              end
          end
      val _ = emit "heap"
      val _ = emit heap_key
      val _ = Option.app (visit true) proof_startup
      val startup_deps =
          case if track_startup then proof_startup else NONE of
              NONE => []
            | SOME startup =>
                if isSome (resolve (holpathdb.subst_pathvars startup ^ ".uo"))
                then !startup_modules @ List.mapPartial
                    (fn Source d => SOME d | _ => NONE) (!inputs)
                else []
      val _ = record false interface
      val _ = List.app (visit false) modules
    in
      (rev (!inputs), startup_deps)
    end

fun physical_target dep =
    let
      val path = toFSpath (tgt_toString dep)
      val real = OS.FileSys.realPath path
      val logical = getOpt (HFS_NameMunge.FStoHOL real, real)
    in
      hm_target.filestr_to_tgt logical
    end handle OS.SysErr _ => dep

fun startup_requires_theory g roots thy =
    let
      open hm_target
      val target = filestr_to_tgt (fromFile (DAT thy))
      val physical = physical_target target
      val script = filestr_to_tgt (fromFile (SML (Script thy)))
      val physical_script = physical_target script
      fun builds_script {command, dir} =
          case command of
              HM_DepGraph.BuiltInCmd (HM_DepGraph.BIC_BuildScript s, _) =>
                let
                  val source =
                      filestr_to_tgt_in_dir dir (fromFile (SML (Script s)))
                in
                  compare (source, script) = EQUAL orelse
                  compare (physical_target source, physical_script) = EQUAL
                end
            | _ => false
      fun is_theory_product dep =
          let
            fun matches s =
                let val dat = setFile (DAT s) dep
                in compare (dat, target) = EQUAL orelse
                   compare (physical_target dat, physical) = EQUAL end
          in case filepart dep of
                 UO (Theory s) => matches s
               | UI (Theory s) => matches s
               | SML (Theory s) => matches s
               | SIG (Theory s) => matches s
               | DAT s => matches s
               | _ => false
          end
      val seen = ref empty_tgtset
      fun visit dep =
          if Binaryset.member (!seen, dep) then false
          else
            let
              val _ = seen := Binaryset.add (!seen, dep)
              val actual = physical_target dep
              fun graph_dependencies d =
                  case Option.mapPartial (HM_DepGraph.peeknode g)
                                         (HM_DepGraph.target_node g d) of
                      NONE => false
                    | SOME nI =>
                        builds_script {command = #command nI, dir = #dir nI}
                        orelse List.exists (visit o #2)
                                 (HM_DepGraph.command_dependencies g nI)
            in
              is_theory_product dep orelse is_theory_product actual orelse
              graph_dependencies dep orelse
              (compare (dep, actual) <> EQUAL andalso graph_dependencies actual)
            end
    in
      List.exists visit roots
    end

fun startup_loads_theory g proof_startup load_path preloaded thy =
    let
      val (_, roots) = load_inputs true (SOME proof_startup)
          {script = "", interface = NONE, modules = [], load_path = load_path,
           preloaded = preloaded, heap_key = "", may_replay = false}
    in
      startup_requires_theory g roots thy
    end handle Unreadable _ => false

fun compute is_regular proof_startup g raw_deps heap ordered =
    let
      fun is_heap d =
          case heap of
              NONE => false
            | SOME h => hm_target.compare (h, d) = EQUAL
      fun ordinary d =
          case hm_target.filepart d of Unhandled _ => true | _ => false
      val script_dir = FileSys.getDir ()
      fun owner path = Option.map #vname (holpathdb.owning_var {path = path})
      val script_owner = owner script_dir
      fun input_name dep =
          let
            val path = tgt_toString dep
            val relative = OS.Path.mkRelative
                             {path = path, relativeTo = script_dir}
                           handle OS.Path.Path => path
            val {isAbs, arcs, ...} = OS.Path.fromString relative
            val external = isAbs orelse
                           (case arcs of ".." :: _ => true | _ => false)
          in
            if external andalso owner path <> script_owner then
              let val portable = holpathdb.reverse_lookup {path = path}
              in if portable = path then relative else portable end
            else relative
          end
      (* Only direct file prerequisites count here. The transitive ML
         graph can contain other directories' heaps or build tools. *)
      val direct_files =
          List.filter (fn d => ordinary d andalso not (is_heap d)) raw_deps
      fun unkeyable_file d =
          (case Option.mapPartial (HM_DepGraph.peeknode g)
                                  (HM_DepGraph.target_node g d) of
               SOME nI => #phony nI
             | NONE => false) orelse
          (let val path = toFSpath (tgt_toString d)
           in OS.FileSys.access (path, []) andalso not (is_regular path) end
           handle OS.SysErr _ => true)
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
            val depset = ref (Binaryset.addList (hm_target.empty_tgtset,
                                                direct_files))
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
                if is_heap d orelse Binaryset.member (!visited, d) then ()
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
                        name = if ordinary dep then input_name dep
                               else fromFile (hm_target.filepart dep),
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
                  (fn ({dep, path, ...}, acc) =>
                      let val d = OS.Path.dir path
                      in if ordinary dep orelse List.exists (fn x => x = d) acc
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
      case List.find unkeyable_file direct_files of
          SOME d => (Unavailable ("not a file prerequisite: " ^
                                  tgt_toString d), g)
        | NONE => case missing of
          _ :: _ =>
            (Missing (map (fn {name,path,...} => {name=name,path=path})
                          missing),
             g)
        | [] =>
          let
            (* Memoise per-dep file hashes on the graph: a shared
               parent (boolTheory.dat, optionTheory.dat, etc.) gets
               hashed once across all targets that reference it
               instead of once per target. *)
            fun hash_file dep name path g =
                case HM_DepGraph.peek_file_hash g dep of
                    SOME h => (h, g)
                  | NONE =>
                    let val h = SHA1.sha1_file {filename = path}
                                handle IO.Io _ =>
                                  raise Unreadable {name = name, path = path}
                                     | OS.SysErr _ =>
                                  raise Unreadable {name = name, path = path}
                    in (h, HM_DepGraph.set_file_hash g dep h) end
            fun field s = Int.toString (size s) ^ ":" ^ s
            fun hash_one ({dep, name, path}, (acc, g)) =
                let
                  val (h, g') = hash_file dep name path g
                  val payload =
                      if ordinary dep then ":file:" ^ field name ^ h else h
                in ((name, payload) :: acc, g') end
            val (hashed_deps_rev, g') = List.foldl hash_one ([], g) deps
            val hashed_deps = List.rev hashed_deps_rev
            val sorted_hashes =
                Listsort.sort (pair_compare (String.compare, String.compare))
                              hashed_deps
            val dep_hashes = map #2 sorted_hashes
            fun hash_input (Tag s, (acc, g)) = (field ("t" ^ s) :: acc, g)
              | hash_input (Trace path, (acc, g)) =
                let
                  val name = OS.Path.file path
                  val value =
                      if not (OS.FileSys.access (path, [])) then "absent"
                      else SHA1.sha1_file {filename = path}
                           handle IO.Io _ =>
                             raise Unreadable {name = name, path = path}
                                | OS.SysErr _ =>
                             raise Unreadable {name = name, path = path}
                in (field ("r" ^ value ^ name) :: acc, g) end
              | hash_input (Source dep, (acc, g)) =
                let
                  val path = resolve_dat_path dep (tgt_toString dep)
                  val name = fromFile (hm_target.filepart dep)
                  val _ = OS.FileSys.access (path, [OS.FileSys.A_READ]) orelse
                          raise Unreadable {name = name, path = path}
                  val (h, g') = hash_file dep name path g
                in
                  (field ("s" ^ h ^ name) :: acc, g')
                end
            val (prefix, g') =
                case ordered of
                    NONE => ([], g')
                  | SOME inputs =>
                    let val (fields, g') = List.foldl hash_input ([], g') inputs
                    in (":poly-load-order:3:"
                        :: field (Int.toString (length fields))
                        :: rev fields, g')
                    end
            val mode = field (getOpt (proof_startup, ""))
            val tmpfile = OS.FileSys.tmpName ()
            val _ = let val out = TextIO.openOut tmpfile
                    in
                      List.app (fn h => TextIO.output (out, h))
                               (":proof-startup:1:" :: mode ::
                                prefix @ dep_hashes);
                      TextIO.closeOut out
                    end
            val key = SHA1.sha1_file {filename = tmpfile}
            val _ = OS.FileSys.remove tmpfile handle OS.SysErr _ => ()
          in
            (Key key, g')
          end
    end handle Unreadable missing => (Missing [missing], g)

fun compute_for_link is_regular proof_startup g deps root =
    case root of
        NONE =>
          (case proof_startup of
               NONE => compute is_regular NONE g deps NONE NONE
             | SOME name =>
                 let val file = name ^ ".uo"
                 in (Missing [{name = file, path = file}], g) end)
      | SOME startup =>
          compute is_regular proof_startup g (startup :: deps) NONE
                  (SOME [Tag "mosml-link", Source startup])

fun compute_for_loads is_regular proof_startup g deps heap loads =
    compute is_regular proof_startup g deps heap
            (SOME (#1 (load_inputs false proof_startup loads)))
    handle Unreadable missing => (Missing [missing], g)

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
