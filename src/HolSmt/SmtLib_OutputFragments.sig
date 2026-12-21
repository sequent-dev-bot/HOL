(* Immutable output fragments for the shared outbound dispatcher. *)
signature SmtLib_OutputFragments =
sig
  type 'a doc

  val text : string -> 'a doc
  val concat : 'a doc list -> 'a doc
  val join : string -> 'a doc list -> 'a doc
  val annotate : 'a -> 'a doc -> 'a doc
  val has_annotations : 'a doc -> bool
  val visit_annotations : ('a * 'a doc * 'scope -> 'scope) ->
    'scope -> 'a doc -> unit

  (* Render the concatenated bytes to a sink, in order. Chunk boundaries
     are unspecified. Sink exceptions propagate unchanged. The traversal
     uses an explicit stack, including for deeply nested concatenations;
     it does not construct intermediate concatenated strings.

     Documents are immutable and may share child documents. Each occurrence
     is rendered: choosing lexical lets to bound the final output belongs
     to the query scheduler, not this byte-preserving fragment algebra.
     There is no global allocation counter, cache, or mutable state. *)
  val render : (string -> unit) -> 'a doc -> unit
end
