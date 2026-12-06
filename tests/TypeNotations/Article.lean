import TypeNotations.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

Operations, relations and notation that the article defines, and variables and notations of the running text.
For every claim `K`:
`claimK`, `meaningfulK` and `obligationK`. `TypeNotations/Statements.lean` compares each
statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeNotations "article.tex"
