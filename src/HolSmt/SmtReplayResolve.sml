(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtReplayResolve :> SmtReplayResolve =
struct
  open SmtReplayGraph SmtReplayUnify
  structure G = SmtReplayGraph
  val ERR = Feedback.mk_HOL_ERR "SmtReplayResolve"
  datatype failure = TypeMismatch | CyclicAssignments | EscapingScope
    | NeedsBinderAdmission | ChangedPreservedRoot
  datatype resolution = Resolution of
    {graph : G.graph,nodes : (int,G.node) Redblackmap.dict,
     roots : G.node list,
     assignment_ids : int Redblackset.set,
     assigned_variables : int Redblackset.set}
  datatype outcome = Resolved of resolution | Refused of failure
  exception Refusal of failure
  fun roots (Resolution {roots,...}) = roots
  fun node (Resolution {nodes,...}) original =
    case Redblackmap.peek (nodes,G.node_id original) of
        SOME result => result
      | NONE => raise ERR "node" "node outside recorded resolution"
  fun is_assignment_source (Resolution {assignment_ids,...}) original =
    Redblackset.member (assignment_ids,G.node_id original)

  fun record_assignment_sources
      (resolution as Resolution {graph,nodes,roots,
                                 assignment_ids,assigned_variables}) sources =
    let
      fun assigned node =
        case G.view graph node of G.Variable (G.SolverFlexible,_) =>
            Redblackset.member (assigned_variables,G.node_id node)
          | _ => false
      fun operands node = case G.view graph node of
          G.Application pair => pair
        | _ => raise ERR "record_assignment_sources"
            "stored source is not an equality"
      fun record (source,ids) =
        let
          val (operator,right) = operands source
          val (head,left) = operands operator
          val _ = (case G.view graph head of
              G.Constant _ => Term.same_const (G.representative graph head)
                boolSyntax.equality
            | _ => false) orelse raise ERR "record_assignment_sources"
              "stored source is not an equality"
          val _ = if assigned left orelse assigned right then () else
            raise ERR "record_assignment_sources"
              "stored source has no assigned solver endpoint"
          val _ = if node resolution left = node resolution right then () else
            raise ERR "record_assignment_sources"
              "stored definition does not resolve to reflexivity"
        in Redblackset.add (ids,G.node_id source) end
    in Resolution {graph = graph,nodes = nodes,roots = roots,
      assignment_ids = List.foldl record assignment_ids sources,
      assigned_variables = assigned_variables} end

  fun prepare_using graph scope binder
      {flexible,assignments,roots,preserved} =
    let
      fun visible node =
        if G.scope_visible graph scope (G.node_scope graph node) then ()
        else raise Refusal EscapingScope
      fun permission (node,table) =
        (visible node;
         case G.view graph node of G.Variable (G.SolverFlexible,_) =>
             Redblackset.add (table,G.node_id node)
           | _ => raise ERR "prepare" "permission to assign a rigid variable")
      val permitted = List.foldl permission
        (Redblackset.empty Int.compare) flexible
      fun assignment ({variable,residue},table) =
        let
          val _ = visible variable
          val _ = visible residue
          val _ = if Redblackset.member (permitted,G.node_id variable) then ()
            else raise ERR "prepare" "assignment outside permitted solver set"
          val _ = if G.type_id graph variable = G.type_id graph residue then ()
            else raise Refusal TypeMismatch
          val _ = if Redblackmap.inDomain (table,G.node_id variable) then
              raise ERR "prepare" "duplicate solver assignment"
            else ()
        in Redblackmap.insert (table,G.node_id variable,residue) end
      val substitutions = List.foldl assignment
        (Redblackmap.mkDict Int.compare) assignments
      val memo = ref (Redblackmap.mkDict Int.compare)
      val visiting = ref (Redblackset.empty Int.compare)
      fun scoped_residue variable residue =
        let
          val declaration = G.node_scope graph variable
          val variables = case G.free_variable_nodes graph residue of
              SOME variables => variables
            | NONE => raise Refusal NeedsBinderAdmission
        in List.app (fn free =>
          if G.scope_visible graph declaration (G.node_scope graph free)
          then () else raise Refusal EscapingScope) variables end
      fun resolve original =
        case Redblackmap.peek (!memo,G.node_id original) of
          SOME node => node
        | NONE =>
          let
            val _ = visible original
            val _ = if Redblackset.member (!visiting,G.node_id original) then
                raise Refusal CyclicAssignments
              else visiting := Redblackset.add (!visiting,G.node_id original)
            val result = case Redblackmap.peek
                (substitutions,G.node_id original) of
                SOME residue =>
                  (scoped_residue original residue;resolve residue)
              | NONE => case G.view graph original of
                  G.Application (operator,operand) =>
                    let val left = resolve operator
                        val right = resolve operand in
                      if left = operator andalso right = operand then original
                      else G.application graph scope (left,right) end
                | G.OpaqueRetained =>
                    if Redblackmap.numItems substitutions = 0 then original
                    else let
                      (* A prior exact Source opening can certify that this
                         retained spelling is independent. Do not reopen it,
                         or replace its original occurrence/representative. *)
                      val opened = G.cached_opened_view graph scope original
                        handle Feedback.HOL_ERR error =>
                          if Feedback.top_structure_of error =
                              "SmtReplayGraph" andalso
                              Feedback.top_function_of error =
                              "cached_opened_view" andalso
                              Feedback.message_of error =
                              "missing discovered record" then
                            raise Refusal NeedsBinderAdmission
                          else raise Feedback.HOL_ERR error
                      val free = case G.free_variable_nodes graph
                          (#node opened) of SOME nodes => nodes
                        | NONE => raise Refusal NeedsBinderAdmission
                    in if List.exists (fn variable => Redblackmap.inDomain
                        (substitutions,G.node_id variable)) free then
                         raise Refusal NeedsBinderAdmission
                       else original end
                | G.AdmittedBinder _ =>
                    let
                      val variables = case G.free_variable_nodes graph original
                        of SOME variables => variables
                         | NONE => raise Refusal NeedsBinderAdmission
                      val affected = List.exists (fn variable =>
                        Redblackmap.inDomain
                          (substitutions,G.node_id variable)) variables
                    in if affected then
                         (case binder {node = original,resolve = resolve} of
                              SOME result =>
                                (visible result;
                                 if G.type_id graph result =
                                    G.type_id graph original then result
                                 else raise Refusal TypeMismatch)
                            | NONE => raise Refusal NeedsBinderAdmission)
                       else original end
                | _ => original
            val _ = memo := Redblackmap.insert
              (!memo,G.node_id original,result)
            val _ = visiting := Redblackset.delete
              (!visiting,G.node_id original)
          in result end
      fun equality {variable,residue} =
        let
          val marker = Term.genvar (G.type_of graph variable)
          val operator = G.constant graph scope (Term.rator (Term.rator
            (boolSyntax.mk_eq (marker,marker))))
        in G.application graph scope
          (G.application graph scope (operator,variable),residue) end
      fun finish () =
        let
          val assignment_sources = List.map equality assignments
          val originals = G.block_reachable graph
            (roots @ preserved @ assignment_sources)
          (* Resolve assignments even if a caller supplied no reachable use. *)
          val _ = List.app (ignore o resolve o #variable) assignments
          val _ = List.app (ignore o resolve) originals
          val _ = List.app (fn original =>
            if resolve original = original then ()
            else raise Refusal ChangedPreservedRoot) preserved
          val resolved = List.map resolve originals
          (* Newly rebuilt constructors already contain resolved children. *)
          val nodes = List.foldl (fn (node,table) =>
            Redblackmap.insert (table,G.node_id node,node)) (!memo) resolved
        in Resolved (Resolution
          {graph = graph,nodes = nodes,
           roots = originals @ resolved,
           assignment_ids = Redblackset.addList
             (Redblackset.empty Int.compare,
              List.map G.node_id assignment_sources),
           assigned_variables = Redblackset.addList
             (Redblackset.empty Int.compare,
              List.map #1 (Redblackmap.listItems substitutions))}) end
    in finish () end handle Refusal reason => Refused reason
  fun prepare graph scope input = prepare_using graph scope
    (fn _ => NONE) input
end
