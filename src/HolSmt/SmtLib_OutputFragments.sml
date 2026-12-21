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

  datatype 'a frame = Documents of 'a doc list

  fun render sink document =
    let
      fun resume [] = ()
        | resume (Documents documents :: pending) = visit documents pending
      and visit [] pending = resume pending
        | visit (child :: remaining) pending =
            render_one child remaining pending
      and render_one (Doc (_,current)) remaining pending =
        case current of
          Text fragment => (sink fragment;visit remaining pending)
        | Concat children => visit children (defer remaining pending)
        | Annotated (_,child) => render_one child remaining pending
      and defer [] pending = pending
        | defer remaining pending = Documents remaining :: pending
    in
      render_one document [] []
    end
end
