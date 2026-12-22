(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtReplayGraph :> SmtReplayGraph =
struct
  val ERR = Feedback.mk_HOL_ERR "SmtReplayGraph"
  datatype node = Node of {id : int}
  datatype scope = Scope of {id : int}
  datatype variable_kind = RigidSource | SolverFlexible | Generated | Bound
  datatype view =
      Variable of variable_kind * Term.term
    | Constant of KernelSig.kernelid
    | Application of node * node
    | OpaqueRetained
    | AdmittedBinder of {binder : node, body : node, frame : scope}
  datatype metric = RawNodes | BinderInclusiveNodes
  type source = {node : node, original : Term.term, bridge : Thm.thm}

  datatype type_key = TypeVariable of string
    | TypeOperator of KernelSig.kernelid * int list
  datatype key = VariableKey of int * int * string * int
    | ConstantKey of KernelSig.kernelid * int
    | ApplicationKey of int * int * int
  type entry = {scope : scope, ty : Type.hol_type, type_id : int,
                term : Term.term, view : view,
                raw : int option, inclusive : int option,
                source : source option ref}
  type frame = {parent : scope option, active : bool ref,
                bindings : ((string * int), node) Redblackmap.dict}
  type cached_type = Type.hol_type * (int * int)
  type index_state =
    {types:(type_key,int) Redblackmap.dict ref,
     keys:(key,node) Redblackmap.dict ref,
     entries:(int * entry) option array,
     frames:(int * frame) array,
     recent:cached_type list ref,
     recent_size:int ref,
     retained:cached_type list ref}
  type graph =
    {next : int ref, next_scope : int ref,
     nodes : (int,entry) Redblackmap.dict ref,
     scopes : (int,frame) Redblackmap.dict ref,
     indices : index_state,
     imports : (int * source) list Array.array,
     binders : (int, (Term.term, node) Redblackmap.dict) Redblackmap.dict ref,
     opened_views : ((int * int), source) Redblackmap.dict ref,
     reserved : string Redblackset.set ref,
     placeholders : (int,Term.term) Redblackmap.dict ref,
     next_name : int ref, next_bound_name : int ref,
     next_flexible_name : int ref,
     equalities : ((int * int), Thm.thm) Redblackmap.dict ref}

  fun node_id (Node {id, ...}) = id
  fun scope_id (Scope {id, ...}) = id
  fun pair_compare fst snd = Lib.pair_compare (fst, snd)
  fun type_compare (TypeVariable a, TypeVariable b) = String.compare (a,b)
    | type_compare (TypeVariable _, _) = LESS
    | type_compare (_, TypeVariable _) = GREATER
    | type_compare (TypeOperator (a,xs), TypeOperator (b,ys)) =
        pair_compare KernelSig.id_compare (Lib.list_compare Int.compare)
          ((a,xs), (b,ys))
  fun key_compare (VariableKey (s,k,n,t), VariableKey (s',k',n',t')) =
        pair_compare (pair_compare Int.compare Int.compare)
          (pair_compare String.compare Int.compare)
          (((s,k),(n,t)), ((s',k'),(n',t')))
    | key_compare (VariableKey _, _) = LESS
    | key_compare (_, VariableKey _) = GREATER
    | key_compare (ConstantKey x, ConstantKey y) =
        pair_compare KernelSig.id_compare Int.compare (x,y)
    | key_compare (ConstantKey _, _) = LESS
    | key_compare (_, ConstantKey _) = GREATER
    | key_compare (ApplicationKey (s,l,r), ApplicationKey (s',l',r')) =
        pair_compare Int.compare (pair_compare Int.compare Int.compare)
          ((s,(l,r)), (s',(l',r')))

  val cap = case Int.maxInt of SOME maximum => maximum
    | NONE => 1073741823
  fun plus a b = if a >= cap - b then cap else a + b
  fun sum a b = case (a,b) of
      (SOME x, SOME y) => SOME (plus 1 (plus x y))
    | _ => NONE
  fun new () : graph =
    let val root_active = ref true
        val vacant = {parent = NONE,active = ref false,
          bindings = Redblackmap.mkDict
            (pair_compare String.compare Int.compare)}
    in
      {next = ref 0, next_scope = ref 1,
       nodes = ref (Redblackmap.mkDict Int.compare),
       scopes = ref (Redblackmap.insert
         (Redblackmap.mkDict Int.compare, 0,
          {parent = NONE, active = root_active,
           bindings = Redblackmap.mkDict
             (pair_compare String.compare Int.compare)})),
       indices =
         {keys=ref (Redblackmap.mkDict key_compare),
          types=ref (Redblackmap.mkDict type_compare),
          entries=Array.array (256,NONE),
          (* 256 scope hints keyed by the low 8 ID bits; each vacant
             slot holds an ID that never maps to that slot. *)
          frames=Array.tabulate (256,fn slot => (slot+1,vacant)),
          recent=ref [],
          recent_size=ref 0,retained=ref []},
       imports = Array.array (4093, []),
       binders = ref (Redblackmap.mkDict Int.compare),
       opened_views = ref (Redblackmap.mkDict
         (pair_compare Int.compare Int.compare)),
       reserved = ref (Redblackset.empty String.compare),
       placeholders = ref (Redblackmap.mkDict Int.compare),
       next_name = ref 0, next_bound_name = ref 0,
       next_flexible_name = ref 0,
       equalities = ref (Redblackmap.mkDict
         (pair_compare Int.compare Int.compare))}
    end
  fun root_scope (g : graph) = Scope {id=0}
  (* Slot of an ID in the 256-entry cache: [id mod 256]. *)
  fun hint_slot id = Word.toIntX (Word.andb (Word.fromInt id,0w255))
  fun lookup_frame (g : graph) frames slot id =
    case Redblackmap.peek (!(#scopes g),id) of
        SOME frame => (Array.update (frames,slot,(id,frame));frame)
      | NONE => raise ERR "scope" "unknown scope"
  fun scope_frame (g : graph) (Scope {id,...}) =
    let
      (* Scopes only append and a frame is never replaced, so a
         direct-mapped hint (256 slots) is exact when its complete ID
         matches. The persistent map stays authoritative. *)
      val frames = #frames (#indices g)
      val slot = hint_slot id
      val (saved,frame) = Array.sub (frames,slot)
    in if saved = id then frame
       else lookup_frame g frames slot id
    end
  fun descendant g scope ancestor =
    if scope = ancestor then true else
    case #parent (scope_frame g scope) of NONE => false
      | SOME parent => descendant g parent ancestor
  (* A closed required scope is never visible. *)
  fun scope_visible g active required =
    !(#active (scope_frame g required)) andalso descendant g active required
  fun close_scope (g : graph) (Scope {id,...}) =
    case Redblackmap.peek (!(#scopes g), id) of
      SOME frame => #active frame := false
    | NONE => raise ERR "scope" "unknown scope"
  fun lookup_entry (g : graph) entries slot id =
    case Redblackmap.peek (!(#nodes g),id) of
        SOME result => (Array.update (entries,slot,SOME (id,result));result)
      | NONE => raise ERR "node" "unknown node"
  fun entry (g : graph) (Node {id,...}) : entry =
    let
      (* Nodes only append. Keep 256 direct-mapped hints, with the
         complete ID checked on every hit. No lookup grows/copies a
         backing table. The persistent map remains authoritative. *)
      val entries = #entries (#indices g)
      val slot = hint_slot id
    in case Array.sub (entries,slot) of
         SOME (saved,result) => if saved=id then result
           else lookup_entry g entries slot id
       | NONE => lookup_entry g entries slot id
    end
  fun node_scope g node = #scope (entry g node)
  fun type_of g node = #ty (entry g node)
  fun type_id g node = #type_id (entry g node)
  fun representative g node = #term (entry g node)
  fun view g node = #view (entry g node)
  fun source_anchor g node = !(#source (entry g node))

  fun semantic_member_name (g:graph) name =
    Redblackset.member (!(#reserved g),name)
  val expensive_type = 64
  fun remember_type (state:index_state) item =
    (#recent state := item :: !(#recent state);
     #recent_size state := !(#recent_size state) + 1)

  fun seek_retained_type (state:index_state) ty =
    let
      fun seek _ [] = NONE
        | seek previous ((item as (saved,data))::rest) =
            if Portable.pointer_eq (saved,ty) then
              (#retained state := List.revAppend (previous,rest);
               remember_type state item;
               SOME data)
            else seek (item::previous) rest
    in seek [] (!(#retained state)) end

  fun seek_type (state:index_state) ty prior entries =
    let
      fun seek _ [] = seek_retained_type state ty
        | seek previous ((item as (saved,data))::rest) =
            if Portable.pointer_eq (saved,ty) then
              (if List.null previous then () else
                 #recent state := item :: List.revAppend (previous,rest);
               SOME data)
            else seek (item::previous) rest
    in seek prior entries end

  (* Keep large shared annotations even when many cheap aliases are new.
     Trim between descents, so a traversal can reuse every subtype it has
     visited, including cheap children reached again from another branch. *)
  fun trim_types (state:index_state) =
    if !(#recent_size state) < 64 then () else
      let
        val entries = !(#recent state)
        fun retain (item as (_,(_,size)), rest) =
          if size = expensive_type then item :: rest else rest
        val retained = List.foldr retain (!(#retained state))
          (List.drop (entries,32))
      in
        #recent state := List.take (entries,32);
        #recent_size state := 32;
        #retained state := retained
      end
  fun type_key (state:index_state) key =
    case Redblackmap.peek (!(#types state),key) of
      SOME id => id
    | NONE =>
        let val id=Redblackmap.numItems (!(#types state))
        in #types state := Redblackmap.insert (!(#types state),key,id);
           id end

  fun type_miss state ty =
    let
      val {Tyop,Args,...}=Type.dest_thy_typeid ty
      val (ids,size)=type_arguments state Args
      val data=(type_key state (TypeOperator (Tyop,ids)),size)
      val _=remember_type state (ty,data)
    in data end
  and child_type state ty =
    if Type.is_vartype ty then
      (type_key state (TypeVariable (Type.dest_vartype ty)),1)
    else
      case seek_type state ty [] (!(#recent state)) of
        SOME data => data
      | NONE => type_miss state ty
  and type_arguments _ [] = ([],1)
    | type_arguments state (child::rest) =
        let val (id,child_size)=child_type state child
            val (ids,size)=type_arguments state rest
        in (id::ids,Int.min (expensive_type,child_size+size)) end

  fun root_miss state ty prior entries =
    case seek_type state ty prior entries of SOME (id,_) => id
    | NONE => (trim_types state; #1 (type_miss state ty))

  fun intern_type (g:graph) ty =
    let val state = #indices g in
      if Type.is_vartype ty then
        type_key state (TypeVariable (Type.dest_vartype ty))
      else
        (case !(#recent state) of
           (first as (saved,(id,_)))::rest =>
             if Portable.pointer_eq (saved,ty) then id
             else root_miss state ty [first] rest
         | [] => root_miss state ty [] [])
    end
  fun reserve_names (g:graph) variables =
    let fun reserve variable =
          let val name= #1 (Term.dest_var variable)
          in if List.exists
              (fn (_,allocated) => #1 (Term.dest_var allocated)=name)
              (Redblackmap.listItems (!(#placeholders g))) then
                raise ERR "reserve_names"
            "frame/schema variable reserved after placeholder allocation"
             else #reserved g := Redblackset.add (!(#reserved g),name) end
    in List.app reserve variables end
  fun fresh (g:graph) fields =
    let val id= !(#next g)
        val node=Node {id=id}
    in #next g := id+1;
       #nodes g := Redblackmap.insert (!(#nodes g),id,fields);node end
  fun intern (g:graph) key fields =
    let val state = #indices g in
      case Redblackmap.peek (!(#keys state),key) of
        SOME node => node
      | NONE =>
          let val node=fresh g fields
          in #keys state := Redblackmap.insert
               (!(#keys state),key,node);node end
    end
  fun kind_id RigidSource = 0 | kind_id SolverFlexible = 1
    | kind_id Generated = 2 | kind_id Bound = 3
  fun variable g scope kind term =
    let
      val scope = case kind of RigidSource => root_scope g | _ => scope
      val (name,ty) = Term.dest_var term
      val tid = intern_type g ty
      val _ = reserve_names g [term]
    in intern g (VariableKey (scope_id scope, kind_id kind, name, tid))
      {scope = scope, ty = ty, type_id = tid, term = term,
       view = Variable (kind,term), raw = SOME 1, inclusive = SOME 1,
       source = ref NONE}
    end
  fun fresh_bound_variable (g : graph) scope lexical =
    let
      val (requested,ty) = Term.dest_var lexical
      fun available name = not (semantic_member_name g name)
      fun choose () =
        let
          val index = !(#next_bound_name g)
          val _ = #next_bound_name g := index + 1
          val name = requested ^ "_" ^ Int.toString index
        in if available name then name else choose () end
      val name = if available requested then requested else choose ()
    in variable g scope Bound (Term.mk_var (name,ty)) end
  fun fresh_flexible_variable (g : graph) scope lexical =
    let
      val (requested,ty) = Term.dest_var lexical
      fun choose () =
        let
          val index = !(#next_flexible_name g)
          val _ = #next_flexible_name g := index + 1
          val name = "smt_solver_" ^ requested ^ "_" ^ Int.toString index
        in if semantic_member_name g name then choose ()
           else name end
    in variable g scope SolverFlexible (Term.mk_var (choose (),ty)) end
  fun constant g scope term =
    let
      val scope = root_scope g
      val {Name,Ty,...} = Term.dest_thy_constid term
      val tid = intern_type g Ty
    in intern g (ConstantKey (Name,tid))
      {scope = scope, ty = Ty, type_id = tid, term = term,
       view = Constant Name, raw = SOME 1, inclusive = SOME 1,
       source = ref NONE}
    end
  fun new_scope (g : graph) parent bindings =
    let
      fun bind ((term,node),table) =
        let
          val (name,ty) = Term.dest_var term
          val tid = intern_type g ty
          val _ = if tid = type_id g node then () else
            raise ERR "new_scope" "binding type mismatch"
          val _ = reserve_names g [term]
        in Redblackmap.insert (table, (name,tid), node) end
      val table = List.foldl bind
        (Redblackmap.mkDict (pair_compare String.compare Int.compare))
        bindings
      val id = !(#next_scope g)
      val scope = Scope {id=id}
    in
      #next_scope g := id + 1;
      #scopes g := Redblackmap.insert (!(#scopes g), id,
        {parent = SOME parent, active = ref true, bindings = table}); scope
    end

  fun lookup_binding (g : graph) scope term =
    let
      val key = (#1 (Term.dest_var term), intern_type g (Term.type_of term))
      fun seek scope =
        let val {parent,bindings,...} =
          case Redblackmap.peek (!(#scopes g), scope_id scope) of
            SOME frame => frame | NONE => raise Redblackmap.NotFound
        in case Redblackmap.peek (bindings,key) of SOME node => SOME node
          | NONE => case parent of NONE => NONE | SOME scope => seek scope
        end
    in seek scope end
  fun declaration_variable_key g (_:scope) term =
    let
      val (name,ty) = Term.dest_var term
    in (name,intern_type g ty) end
  fun resolve_variable g scope term =
    case lookup_binding g scope term of SOME node => node
      | NONE => variable g (root_scope g) RigidSource term
  fun resolve_reference g scope term default =
    let
      val _ = if intern_type g (Term.type_of term) = type_id g default then ()
        else raise ERR "resolve_reference" "declaration type mismatch"
    in case lookup_binding g scope term of
          SOME node => node | NONE => default
    end
  fun make_application original g scope (operator,operand) =
    let
      val left = entry g operator
      val right = entry g operand
      val (domain,range) = Type.dom_rng (#ty left)
      val _ = if intern_type g domain = #type_id right then () else
        raise ERR "application" "application operand type mismatch"
      val tid = intern_type g range
      val constructed =
        SmtReplayLeafProof.application (#term left) (#term right)
      (* Keep the source pointer when its children are already canonical. *)
      val term = case original of
          SOME (term, f, x) =>
            if Portable.pointer_eq (f, #term left) andalso
               Portable.pointer_eq (x, #term right) then term else constructed
        | NONE => constructed
    in intern g
      (ApplicationKey (scope_id scope,node_id operator,node_id operand))
      {scope = scope, ty = range, type_id = tid, term = term,
       view = Application (operator,operand),
       raw = sum (#raw left) (#raw right),
       inclusive = sum (#inclusive left) (#inclusive right), source = ref NONE}
    end

  val application = make_application NONE

  (* Hashes are bounded routing hints, never equality claims. Abstractions
     are opaque here; no dest_abs/body/free-variable query occurs. *)
  val physical_hint = SmtReplayImport.pointer_bucket 4 4093
  fun memo_row_peek (g : graph) scope term bucket =
    List.find (fn (frame, source) => frame = scope_id scope andalso
          Portable.pointer_eq (#original source, term))
      (Array.sub (#imports g, bucket))
  fun memo_peek g scope term =
    Option.map #2 (memo_row_peek g scope term (physical_hint term))
  fun memo_save (g : graph) scope (source : source) =
    let val bucket = physical_hint (#original source) in
      Array.update (#imports g, bucket,
        (scope_id scope, source) :: Array.sub (#imports g, bucket))
    end

  fun source_for g original node theorem =
    let
      val source = {node = node, original = original, bridge = theorem}
      val anchor = #source (entry g node)
      val _ = if Option.isSome (!anchor) then () else anchor := SOME source
    in source end

  (* The Type summary selects a checked proof, never an equality
     verdict or new admission limit. Small native comparisons stay native:
     they must not incur the cold full-GC cost of runtime sharing. *)
  fun atomic_equality g left right =
    if Portable.pointer_eq (left,right) then Thm.REFL left
    else if SmtReplayLeafProof.same_atom left right andalso
        (Thm.kernelid = "expknl" orelse not (Portable.pointer_eq
          (Term.type_of left, Term.type_of right))) andalso
        (if Thm.kernelid = "expknl" then
           SmtReplayLeafProof.large_type (fn _ => ()) (Term.type_of left)
         else SmtReplayLeafProof.large_type_pair (fn _ => ())
           (Term.type_of left) (Term.type_of right)) then
      ((if Thm.kernelid = "expknl" andalso Term.is_var left andalso
           Portable.pointer_eq (Term.type_of left, Term.type_of right) then
          SmtReplayLeafProof.shared_variable left right
        else SmtReplayLeafProof.redex_equality left right)
       handle Feedback.HOL_ERR _ => raise Feedback.mk_HOL_ERR
         "Thm" "ALPHA" "Terms not alpha-convertible")
    else Thm.ALPHA left right

  fun import_atom g scope term =
    let
      val node = if Term.is_var term then
          case lookup_binding g scope term of SOME node => node
            | NONE => variable g (root_scope g) RigidSource term
        else constant g scope term
      (* Environments may denote different terms. Parser elaboration is not
         permission to invent a source bridge; the kernel still checks it. *)
    in (node,atomic_equality g term (representative g node)) end

  fun align_application original left right canonical =
    let
      val theorem = Thm.MK_COMB (left,right)
      val (rebuilt,rebuilt_right) = Term.dest_eq (Thm.concl theorem)
    in Thm.TRANS (Thm.ALPHA original rebuilt)
      (Thm.TRANS theorem (Thm.ALPHA rebuilt_right canonical)) end

  datatype import_plan = ImportPlan of
    {graph : graph,scope : scope,maximum : int,original : Term.term}
  (* Most plans visit few uncached terms. Allocate the bucket array only
     once the small list fills, preserving the hash on larger imports. *)
  local
    datatype import_seen =
        Small of int * Term.term list
      | Buckets of Term.term list Array.array
  in
  fun new_import_seen () =
    let
      val seen = ref (Small (0,[]))
      fun mark_bucket table term index =
        let val held = Array.sub (table,index)
        in if List.exists (fn old => Portable.pointer_eq (old,term)) held
           then false
           else (Array.update (table,index,term::held);true)
        end
      fun mark term bucket =
        case !seen of
          Buckets table => mark_bucket table term bucket
        | Small (size,held) =>
            if List.exists (fn old => Portable.pointer_eq (old,term)) held
            then false
            else if size < 8 then (seen := Small (size+1,term::held);true)
            else
              let
                val table = Array.array (4093,[])
                val _ = List.app
                  (fn old => ignore (mark_bucket table old (physical_hint old)))
                  (List.rev held)
                val _ = seen := Buckets table
              in mark_bucket table term bucket end
    in mark end
  end

  (* Public applications only; abstractions remain opaque and unopened.
     Count exposed DAG misses before constructing any alpha bridges. *)
  fun plan_imports g scope maximum originals =
    let
      val _ = if maximum >= 1 then () else
        raise ERR "import" "nonpositive application import budget"
      val mark_seen = new_import_seen ()
      val observations = ref 0
      fun visit term =
        let val bucket = physical_hint term in
          case memo_row_peek g scope term bucket of
            SOME _ => ()
          | NONE => missing term bucket
        end
      and missing term bucket =
        if not (mark_seen term bucket) then ()
        else
          let
            val _ = observations := !observations+1
            val _ = if !observations <= maximum then () else
              raise ERR "import"
                "application import DAG budget exhausted"
          in if Term.is_comb term then
               let val (f,x) = Term.dest_comb term in visit f;visit x end
             else if Term.is_var term orelse Term.is_const term orelse
                 Term.is_abs term then () else
               raise ERR "import" "unexpected public term constructor"
          end
      fun plan original =
        let val _ = observations := 0
            val _ = visit original
        in ImportPlan {graph = g, scope = scope, maximum = maximum,
                       original = original} end
    in List.map plan originals end

  fun plan_import g scope maximum original =
    List.hd (plan_imports g scope maximum [original])
  fun import_term g scope maximum original =
    let
      val observations = ref 0
      fun charge () = case maximum of
          NONE => ()
        | SOME limit =>
            if !observations < limit then observations := !observations + 1
            else raise ERR "import" "application import DAG budget exhausted"
      fun visit term = case memo_peek g scope term of
          SOME source => source
        | NONE =>
          let
            val _ = charge ()
            val (node,theorem) =
              if Term.is_comb term then
                let
                  val (left,right) = Term.dest_comb term
                  val l = visit left and r = visit right
                  val source = case maximum of
                      SOME _ => SOME (term, left, right)
                    | NONE => NONE
                  val node = make_application source g scope (#node l, #node r)
                  val result = representative g node
                  val theorem = if Option.isSome source andalso
                                      Portable.pointer_eq (term, result)
                    then Thm.REFL term else
                    align_application term (#bridge l) (#bridge r) result
                in (node,theorem) end
              else if Term.is_var term orelse Term.is_const term then
                import_atom g scope term
              else if Term.is_abs term then
                let
                  val ty = Term.type_of term
                  val node = fresh g
                    {scope = scope, ty = ty, type_id = intern_type g ty,
                     term = term, view = OpaqueRetained,
                     raw = NONE, inclusive = NONE, source = ref NONE}
                in (node,Thm.REFL term) end
              else raise ERR "import" "unexpected public term constructor"
            val source = source_for g term node theorem
            val _ = memo_save g scope source
          in source end
    in visit original end

  fun execute_import (ImportPlan {graph,scope,maximum,original}) =
    import_term graph scope (SOME maximum) original

  fun import_uncapped g scope original = import_term g scope NONE original

  fun import g scope maximum original =
    execute_import (plan_import g scope maximum original)

  fun retain_source g scope original =
    (case memo_peek g scope original of SOME source => source
     | NONE =>
       let
         val ty = Term.type_of original
         val node = fresh g
           {scope=scope,ty=ty,type_id=intern_type g ty,term=original,
            view=OpaqueRetained,raw=NONE,inclusive=NONE,source=ref NONE}
         val source = source_for g original node (Thm.REFL original)
         val _ = memo_save g scope source
       in source end)

  fun fold_reachable descend_binders collect g roots initial =
    let
      fun pending node rest = case view g node of
          Application (left,right) => left :: right :: rest
        | AdmittedBinder {binder,body,...} =>
            if descend_binders then binder :: body :: rest else rest
        | _ => rest
      fun loop [] _ result = result
        | loop (node::rest) visited result =
          if Redblackset.member (visited,node_id node) then
            loop rest visited result
          else loop (pending node rest)
            (Redblackset.add (visited,node_id node)) (collect (node,result))
    in loop roots (Redblackset.empty Int.compare) initial end
  fun reachable_using descend_binders g roots =
    List.rev (fold_reachable descend_binders (op ::) g roots [])
  val reachable = reachable_using true
  val block_reachable = reachable_using false

  (* Applications combine their children's sizes at construction. An unknown
     size means an opaque descendant, which stays opaque in this node. *)
  fun unfolded_nodes g metric limit node =
    let
      val _ = if limit >= 0 andalso limit < cap then () else
        raise ERR "unfolded_nodes" "invalid size limit"
      val fields = entry g node
      val size = case metric of RawNodes => #raw fields
                              | BinderInclusiveNodes => #inclusive fields
    in Option.map (fn n => Int.min (limit+1,n)) size end
  exception UnknownFreeVariables

  fun free_variable_nodes g root =
    let
      val initial = (Redblackset.empty Int.compare,[])
      fun loop [] _ variables =
            SOME (List.map #2 (Redblackmap.listItems variables))
        | loop ((node,context as (excluded,exclusions))::rest) visited
            variables =
          let
            val fields = entry g node
            val key = (node_id node,exclusions)
          in if Redblackset.member (visited,key) then
              loop rest visited variables
            else
              let
                val visited = Redblackset.add (visited,key)
                fun next pending vars = loop pending visited vars
              in case #view fields of
                  OpaqueRetained => raise UnknownFreeVariables
                | Variable _ =>
                    next rest
                      (if Redblackset.member (excluded,node_id node) then
                         variables
                       else Redblackmap.insert (variables,node_id node,node))
                | Application (left,right) =>
                    next ((left,context)::(right,context)::rest) variables
                | AdmittedBinder {binder,body,...} =>
                    let val bound = Redblackset.add (excluded,node_id binder)
                        (* All descendants in this binder context can share
                           the same ordered IDs in their visited keys. *)
                        val context = (bound,Redblackset.listItems bound)
                    in next ((body,context)::rest) variables end
                | Constant _ => next rest variables
              end
          end
    in loop [(root,initial)]
      (Redblackset.empty
        (pair_compare Int.compare (Lib.list_compare Int.compare)))
      (Redblackmap.mkDict Int.compare)
    end handle UnknownFreeVariables => NONE

  fun placeholder (g : graph) node =
    let val fields = entry g node
    in
      case Redblackmap.peek (!(#placeholders g),node_id node) of
        SOME term => term
      | NONE =>
        let
          fun choose () =
            let
              val id = !(#next_name g)
              val _ = #next_name g := id + 1
              val name = "__smt_replay_" ^ Int.toString id
            in if semantic_member_name g name then choose ()
               else name end
          val name = choose ()
          val term = Term.mk_var (name,#ty fields)
          val _ = #reserved g := Redblackset.add (!(#reserved g),name)
          val _ = #placeholders g := Redblackmap.insert
            (!(#placeholders g),node_id node,term)
        in term end
    end

  fun reserve_schema_holes (g : graph) pairs =
    let
      fun reserve (term,node) =
        case Redblackmap.peek (!(#placeholders g),node_id node) of
            SOME owned =>
              if Portable.pointer_eq (term,owned) then ()
              else reserve_names g [term]
          | NONE => reserve_names g [term]
    in List.app reserve pairs end

  fun abstraction g scope maximum (binder,body) =
    let
      val binder_fields = entry g binder
      val body_fields = entry g body
      val raw = Option.map (plus 1) (#raw body_fields)
      val inclusive = sum (#inclusive binder_fields) (#inclusive body_fields)
      val _ = case raw of SOME size =>
          if size <= maximum then () else
            raise ERR "abstraction" "bounded binder budget exhausted"
        | NONE => raise ERR "abstraction" "opaque binder body is unadmitted"
      val binder_name = #1 (Term.dest_var (#term binder_fields))
      val _ = case free_variable_nodes g body of NONE =>
          raise ERR "abstraction" "unknown free-variable binder body"
        | SOME variables => List.app (fn node =>
            if node <> binder andalso
               type_id g node = #type_id binder_fields andalso
               #1 (Term.dest_var (representative g node)) = binder_name then
              raise ERR "abstraction"
                "binder captures a different graph variable"
            else ()) variables
      val term = Term.mk_abs (#term binder_fields,#term body_fields)
      val ty = Type.mk_type ("fun",[#ty binder_fields,#ty body_fields])
      (* [ty] is a new object, which the recent-Type cache cannot hit; its
         argument IDs are known. *)
      val type_id =
        case Redblackmap.peek (!(#types (#indices g)),
            TypeOperator (#Tyop (Type.dest_thy_typeid ty),
              [#type_id binder_fields,#type_id body_fields])) of
          SOME id => id
        | NONE => intern_type g ty
    in fresh g
      {scope = scope, ty = ty, type_id = type_id, term = term,
       view = AdmittedBinder {binder = binder,body = body,
                             frame = #scope binder_fields},
       raw = raw, inclusive = inclusive, source = ref NONE}
    end

  fun rehome g scope original =
    let
      val memo = ref (Redblackmap.mkDict Int.compare)
      fun visit node = case Redblackmap.peek (!memo,node_id node) of
          SOME source => source
        | NONE =>
            let
              val fields = entry g node
              val term = #term fields
              val (result,bridge) =
                if scope_visible g scope (#scope fields) then
                  (node,Thm.REFL term)
                else case #view fields of
                    Application (operator,operand) =>
                      let val left = visit operator val right = visit operand
                          val result = application g scope
                            (#node left,#node right)
                      in (result,align_application term (#bridge left)
                        (#bridge right) (representative g result)) end
                  | AdmittedBinder _ =>
                      let
                        val result = fresh g
                          {scope = scope,ty = #ty fields,
                           type_id = #type_id fields,term = term,
                           view = #view fields,raw = #raw fields,
                           inclusive = #inclusive fields,source = ref NONE}
                      in (result,Thm.REFL term) end
                  | _ => raise ERR "rehome"
                      "retained node cannot escape its declaring frame"
              val source = source_for g term result bridge
              val _ = memo := Redblackmap.insert (!memo,node_id node,source)
            in source end
    in visit original end

  (* Check the full raw size once. Nested abstractions are inside the
     bounded body and still undergo the capture checks in abstraction. *)
  fun admit_binder_within (g : graph) scope maximum original =
    let
      val table = Option.getOpt
        (Redblackmap.peek (!(#binders g),scope_id scope),
         Redblackmap.mkDict Term.compare)
    in case Redblackmap.peek (table,original) of
        SOME node => source_for g original node
          (Thm.ALPHA original (representative g node))
      | NONE =>
        let
          val (binder_term,body_term) = Term.dest_abs original
          val frame = new_scope g scope []
          val binder = variable g frame Bound binder_term
          val body_frame = new_scope g frame [(binder_term,binder)]
          fun bounded term = case memo_peek g body_frame term of
              SOME source =>
                (case view g (#node source) of OpaqueRetained => compute term
                 | _ => source)
            | NONE => compute term
          and compute term =
            let val source =
              if Term.is_abs term then
                admit_binder_within g body_frame maximum term
              else if Term.is_comb term then
              let
                val (left,right) = Term.dest_comb term
                val l = bounded left and r = bounded right
                val node = application g body_frame (#node l,#node r)
              in source_for g term node
                (align_application term (#bridge l) (#bridge r)
                  (representative g node)) end
              else import g body_frame maximum term
              val _ = memo_save g body_frame source
            in source end
          val body = bounded body_term
          val node = abstraction g scope maximum (binder, #node body)
          val theorem = Thm.TRANS
            (Thm.ALPHA original
              (Term.mk_abs (binder_term,#original body)))
            (Thm.TRANS (Thm.ABS binder_term (#bridge body))
              (Thm.ALPHA
                (Term.mk_abs (binder_term,representative g (#node body)))
                (representative g node)))
          val source = source_for g original node theorem
          val table = Redblackmap.insert (table,original,node)
          val _ = #binders g := Redblackmap.insert
            (!(#binders g),scope_id scope,table)
        in source end
    end

  fun admit_binder g scope maximum original =
    if not (Term.is_abs original) then
      raise ERR "admit_binder" "not an abstraction"
    else case SmtReplayImport.bounded_raw_size maximum original of
        NONE => raise ERR "admit_binder" "bounded binder budget exhausted"
      | SOME _ => admit_binder_within g scope maximum original

  (* Cache the checked bridge from the original node to its opened view. *)
  fun record_opened_view (g : graph) scope maximum original =
    let
      val _ = if maximum > 0 then () else
        raise ERR "record_opened_view" "nonpositive discovery budget"
      val remaining = ref maximum
      fun key node = (scope_id scope,node_id node)
      fun visit node =
        (case Redblackmap.peek (!(#opened_views g),key node) of
           SOME source => source
         | NONE =>
           let
             val _ = if !remaining > 0 then remaining := !remaining-1
               else raise ERR "record_opened_view"
                 "opened recipe discovery budget exhausted"
             val term = representative g node
             val source = case view g node of
                 OpaqueRetained => admit_binder g scope maximum term
               | Application (operator,operand) =>
                   let val l = visit operator
                       val r = visit operand
                       val rich = application g scope (#node l,#node r)
                       val bridge = align_application term (#bridge l)
                         (#bridge r) (representative g rich)
                   in source_for g term rich bridge end
               | _ => source_for g term node (Thm.REFL term)
             val _ = #opened_views g := Redblackmap.insert
               (!(#opened_views g),key node,source)
           in source end)
    in visit original end

  fun cached_opened_view (g : graph) scope original =
    case Redblackmap.peek (!(#opened_views g),
        (scope_id scope,node_id original)) of SOME source => source
      | NONE => raise ERR "cached_opened_view" "missing discovered record"

  fun equality (g : graph) (left,right) =
    let
      val l = entry g left and r = entry g right
      val key = (node_id left,node_id right)
      val _ = if #type_id l = #type_id r then () else
        raise ERR "equality" "node types differ"
    in case Redblackmap.peek (!(#equalities g),key) of
        SOME theorem => theorem
      | NONE =>
        let
          val theorem = if left = right then Thm.REFL (#term l) else
            case (#view l,#view r) of
              (Application (lf,lx), Application (rf,rx)) =>
                align_application (#term l) (equality g (lf,rf))
                  (equality g (lx,rx)) (#term r)
            | (Variable (lk,lv),Variable (rk,rv)) =>
                if lk = rk andalso #scope l = #scope r then
                  atomic_equality g lv rv else
                  raise ERR "equality" "variable ownership differs"
            | (Constant lc,Constant rc) =>
                if KernelSig.id_compare (lc,rc) = EQUAL then
                  atomic_equality g (#term l) (#term r) else
                  raise ERR "equality" "constant declarations differ"
            | (AdmittedBinder _,AdmittedBinder _) =>
                Thm.ALPHA (#term l) (#term r)
            | (OpaqueRetained,OpaqueRetained) =>
                if Portable.pointer_eq (#term l,#term r) then
                  Thm.REFL (#term l) else
                  raise ERR "equality" "independent opaque binders unadmitted"
            | _ => raise ERR "equality" "constructors differ"
          val _ = #equalities g := Redblackmap.insert
            (!(#equalities g),key,theorem)
        in theorem end
    end

end
