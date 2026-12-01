signature DeclaredTables =
sig

  (* A hermetic script's simpset and compset come from what its header
     declares, not from whatever else the process has loaded.

     set_from_declarations ancestors libs (called by the header of a
     theory marked [hermetic], right after its grammar is set) records
     ancestors as the theory's parents for the simpset, TypeBase and
     compset data, so that its descendants inherit those and nothing
     else, and then sets
       - the simpset to the merge of the ancestors' simpsets, their
         datatypes' rewrites, and the updates the visible libraries made
         while they loaded, in load order;
       - the compset to what the ancestors' theories give, each after its
         parents, then the visible libraries' compset updates.

     The visible libraries are the declared ones (libs: those the header
     opens and those in Libs), the ML modules the ancestors' theories
     load, and, recursively, what each of these re-exports. *)
  val set_from_declarations : string list -> string list -> unit
  val visible_libraries : string list -> string list -> string list

  (* Called by a library while it loads: make the updates of the named
     libraries, or of every module it loads (directly or not), visible
     to scripts that declare it. *)
  val reexport : string list -> unit
  val reexport_loaded : unit -> unit

  (* The alternative rule: every library re-exports what it loads. *)
  val every_library_reexports : bool ref

end
