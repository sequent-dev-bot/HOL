(* The frontier heap of the BEST_FIRST driver.

   The leftist min-heap itself is mlibHeap.  This structure adds
   operations on equal minima and retains the comparator that mlibHeap
   does not expose. *)
structure searchHeap :> searchHeap =
struct

  datatype 'a heap = Heap of ('a * 'a -> order) * 'a mlibHeap.heap

  fun empty compare = Heap (compare, mlibHeap.empty compare)

  fun add x (Heap (compare, heap)) = Heap (compare, mlibHeap.add x heap)

  fun is_empty (Heap (_, heap)) = mlibHeap.is_empty heap

  (* Raises Empty on an empty heap. *)
  fun delete_min (Heap (compare, heap)) =
    let val (value, remaining) = mlibHeap.remove heap
    in (value, Heap (compare, remaining)) end

  (* Raises Empty on an empty heap.  The first minimum, with every entry
     equal to it removed; the children of the first different minimum are
     not merged. *)
  fun delete_min_class (Heap (compare, heap)) =
    let
      val (first, rest) = mlibHeap.remove heap
      fun drop heap =
        if mlibHeap.is_empty heap orelse
           compare (mlibHeap.top heap, first) <> EQUAL then
          Heap (compare, heap)
        else drop (#2 (mlibHeap.remove heap))
    in
      (first, drop rest)
    end

end
