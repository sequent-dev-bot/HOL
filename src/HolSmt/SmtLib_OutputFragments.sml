structure SmtLib_OutputFragments :> SmtLib_OutputFragments =
struct
  datatype 'a doc = Doc of bool * 'a node
  and 'a node =
      Text of string
    | Concat of 'a doc list
    | Annotated of 'a * 'a doc

  fun has_annotations (Doc (marked,_)) = marked

  fun text fragment = Doc (false,Text fragment)

  fun concat [document] = document
    | concat documents =
        Doc (List.exists has_annotations documents,Concat documents)

  fun annotate value document = Doc (true,Annotated (value,document))

  fun visit_annotations enter initial document =
    let
      fun visit [] = ()
        | visit ((_, []) :: rest) = visit rest
        | visit ((scope, Doc (marked,node) :: siblings) :: rest) =
            let val pending =
                  if null siblings then rest else (scope,siblings) :: rest
            in
              if not marked then visit pending
              else
                case node of
                  Concat children => visit ((scope,children) :: pending)
                | Annotated (value,child) =>
                    visit ((enter (value,child,scope),[child]) :: pending)
                | Text _ => visit pending
            end
    in visit [(initial,[document])] end

  fun join separator [] = concat []
    | join separator (first :: rest) =
        let
          val between = text separator
          fun collect [] reversed = concat (List.rev reversed)
            | collect (document :: remaining) reversed =
                collect remaining (document :: between :: reversed)
        in
          collect rest [first]
        end

  (* Keep siblings on an explicit stack for deeply nested expressions. *)
  fun render sink document =
    let
      fun visit [] [] = ()
        | visit [] (next :: pending) = visit next pending
        | visit (Doc (_, Text fragment) :: rest) pending =
            (sink fragment; visit rest pending)
        | visit [Doc (_, Concat children)] pending = visit children pending
        | visit (Doc (_, Concat children) :: rest) pending =
            visit children (rest :: pending)
        | visit (Doc (_, Annotated (_,child)) :: rest) pending =
            visit (child :: rest) pending
    in visit [document] [] end
end
