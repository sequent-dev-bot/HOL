structure HM_HeapKey :> HM_HeapKey =
struct

structure FS = OS.FileSys
structure Path = OS.Path
structure ST = Posix.FileSys.ST

type file_digest = string * string
datatype origin = NoState | Recorded of string | Opaque of string
type identity =
    {origin : origin, files : file_digest list, root : string,
     may_replay : bool}

exception Invalid

fun encode fields =
    String.concat (map (fn s => Int.toString (size s) ^ ":" ^ s) fields)

fun digest_bytes bytes =
    let
      val len = Word8Vector.length bytes
      fun next (i, n) =
          let val k = Int.min (n, len - i)
          in (Word8VectorSlice.vector
                  (Word8VectorSlice.slice (bytes, i, SOME k)),
              i + k)
          end
    in SHA1.sha1String next 0 end

val digest = digest_bytes o Byte.stringToBytes o encode

fun decode text =
    let
      val len = size text
      fun fieldEnd j =
          if j = len then raise Invalid
          else if String.sub (text, j) = #":" then j
          else if Char.isDigit (String.sub (text, j)) then fieldEnd (j + 1)
          else raise Invalid
      fun loop i fields =
          if i = len then rev fields
          else
            let
              val j = fieldEnd i
              val n = case Int.fromString (String.substring (text, i, j - i)) of
                          SOME n => n
                        | NONE => raise Invalid
              val k = j + 1
            in
              if n > len - k then raise Invalid
              else loop (k + n) (String.substring (text, k, n) :: fields)
            end
    in loop 0 [] end

fun protect f x =
    SOME (f x)
    handle IO.Io _ => NONE | OS.SysErr _ => NONE | Fail _ => NONE
         | Overflow => NONE | Invalid => NONE
         | Path.Path => NONE | Path.InvalidArc => NONE

val standards =
    map (fn file => Path.concat (Path.concat (Systeml.HOLDIR, "bin"), file))
        ["hol.state.min", "hol.state0", "hol.state"]

fun is_standard path =
    case protect FS.realPath path of
        NONE => false
      | SOME actual =>
          List.exists (fn p => protect FS.realPath p = SOME actual) standards

fun info path =
    let
      val st = Posix.FileSys.stat path
    in
      (ST.dev st, ST.ino st, ST.size st, ST.mtime st, ST.ctime st)
    end

val file_hashes = ref (Binarymap.mkDict String.compare :
    (string, (Posix.FileSys.dev * Posix.FileSys.ino * Position.int *
              Time.time * Time.time) * string) Binarymap.dict)

fun clear_file_hashes () = file_hashes := Binarymap.mkDict String.compare

fun valid_digest s =
    size s = 40 andalso
    CharVector.all (fn c => Char.isDigit c orelse (#"a" <= c andalso c <= #"f"))
                   s

fun shasum path =
    if Systeml.SHASUM = "" orelse
       not (FS.access (Systeml.SHASUM, [FS.A_EXEC])) then NONE
    else
      let
        val child = Unix.execute (Systeml.SHASUM, [path])
        val line = TextIO.inputLine (Unix.textInstreamOf child)
                   handle e => (ignore (Unix.reap child); raise e)
        val status = Unix.reap child
      in
        case String.tokens Char.isSpace (getOpt (line, "")) of
            h :: _ =>
              if OS.Process.isSuccess status andalso valid_digest h
              then SOME h else NONE
          | [] => NONE
      end handle OS.SysErr _ => NONE | IO.Io _ => NONE

fun hash_file path =
    let
      val current = info path
      fun hash () =
          let
            val h = case shasum path of
                        SOME h => h
                      | NONE => SHA1.sha1_file {filename = path}
            val _ = if info path = current then () else raise Invalid
          in file_hashes := Binarymap.insert (!file_hashes, path, (current, h));
             h
          end
    in
      case Binarymap.peek (!file_hashes, path) of
          SOME (previous, h) => if previous = current then h else hash ()
        | NONE => hash ()
    end

val sidecar = Holmake_tools.heapkey_path
val version = Holmake_tools.heapkey_version

fun installation () = FS.realPath Systeml.HOLDIR

fun valid_file (path, recorded) =
    Path.isAbsolute path andalso hash_file path = recorded

fun read path =
    let
      val metadata = sidecar path
      val _ = if Holmake_tools.generated_heapkey metadata then ()
              else raise Invalid
      val stream = TextIO.openIn metadata
      val text = TextIO.inputAll stream
                 handle e => (TextIO.closeIn stream; raise e)
      val _ = TextIO.closeIn stream
      fun fields ["no-state", root] = ([], root)
        | fields ("ancestor" :: path :: hash :: rest) =
            let val (files, root) = fields rest
            in ((path, hash) :: files, root) end
        | fields _ = raise Invalid
    in
      case decode text of
          ver :: key :: h :: replay :: rest =>
            let
              val may_replay = case replay of
                                   "true" => true
                                 | "false" => false
                                 | _ => raise Invalid
              val (parents, root) = fields rest
              val files = (path, h) :: parents
              (* Publishing checked the embedded parent references. Matching
                 every image also validates those references under MLton. *)
              val _ = if ver = version andalso valid_digest key andalso
                         root = installation () andalso
                         List.all valid_file files
                      then () else raise Invalid
            in {origin = Recorded key, files = files, root = root,
                may_replay = may_replay}
            end
        | _ => raise Invalid
    end

fun image_chain path =
    let
      fun walk seen path =
          let
            val resolved = FS.realPath path
            val _ =
                if Path.isAbsolute path andalso
                   not (Binaryset.member (seen, resolved)) then ()
                else raise Invalid
            val file = (path, hash_file path)
          in
            file :: (case PolyML.SaveState.showParent path of
                         NONE => []
                       | SOME parent =>
                           walk (Binaryset.add (seen, resolved)) parent)
          end
    in walk (Binaryset.empty String.compare) path end

fun opaque path =
    let
      val root = installation ()
      val files = image_chain path
    in
      {origin = Opaque (digest (root :: map #2 files)), files = files,
       root = root, may_replay = true}
    end

fun identify_portable NONE = protect (fn () =>
      {origin = NoState, files = [], root = installation (),
       may_replay = false}) ()
  | identify_portable (SOME path) = protect read path

fun identify state =
    case identify_portable state of
        SOME id => SOME id
      | NONE => Option.join (Option.map (protect opaque) state)

fun key ({origin, ...} : identity) =
    case origin of
        NoState => "poly:no-state"
      | Recorded key => "recorded:" ^ key
      | Opaque key => "opaque:" ^ key
fun may_replay ({may_replay, ...} : identity) = may_replay

fun remove path = FS.remove path handle OS.SysErr _ => ()
fun invalidate path =
    let val metadata = sidecar path
    in if Holmake_tools.generated_heapkey metadata then remove metadata
       else ()
    end

fun publish path ({origin, files, root, ...} : identity)
            {key, may_replay} =
    let
      fun write () =
          if root = installation () andalso
             (case origin of Opaque _ => false | _ => true) then
            let
              val (image, parents) =
                  case image_chain path of
                      (_, hash) :: parents => (hash, parents)
                    | [] => raise Invalid
              val _ = if parents = files then () else raise Invalid
              val temp = FS.tmpName ()
              val _ = remove temp
              val dest = sidecar path
              val staged = dest ^ "." ^ Path.file temp
              val payload = encode
                  ([version, key, image, Bool.toString may_replay] @
                   List.concat (map (fn (p, h) => ["ancestor", p, h]) parents) @
                   ["no-state", root])
            in
              (let
                 val stream = TextIO.openOut staged
                 val _ = TextIO.output (stream, payload)
                         handle e => (TextIO.closeOut stream; raise e)
                 val _ = TextIO.closeOut stream
               in
                 (* A sidecar may be a user's file, including a symlink. *)
                 if Systeml.isUnix then
                   (Posix.FileSys.link {old = staged, new = dest};
                    remove staged)
                 else if FS.access (dest, []) then remove staged
                 else FS.rename {old = staged, new = dest}
               end)
              handle e => (remove staged; raise e)
            end
          else ()
    in ignore (protect write ()) end

end
