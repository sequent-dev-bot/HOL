signature LoadLog =
sig

  (* What modules declare as they load, such as their updates of a table,
     kept by module so that a table can be rebuilt from chosen modules in a
     chosen order.  A module's entries are dropped when it is loaded again,
     and when its load fails. *)
  type 'a t

  val new     : string -> 'a t

  (* record an entry under the named module *)
  val add     : 'a t -> string -> 'a -> unit

  (* record an entry under the module this thread is loading, if any *)
  val loading : 'a t -> 'a -> unit

  (* the entries so far: the modules in the order given, each one's entries
     in the order it made them *)
  val entries : 'a t -> string list -> 'a list

  (* replay f x is f x, where f runs logged updates again.  What is loaded
     mustn't show in the result, so on this thread the functions made with
     outside_replay raise a HOL_ERR meanwhile. *)
  val replay         : ('a -> 'b) -> 'a -> 'b
  val outside_replay : ('a -> 'b) -> 'a -> 'b

end
