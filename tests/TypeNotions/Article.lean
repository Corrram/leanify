import TypeNotions.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

Notions that the article defines for relations, operations, subsets and maps, sums and products over finite sets, sets of relations and of maps, and families of objects.
For every claim `K`:
`claimK`, `meaningfulK` and `obligationK`. `TypeNotions/Statements.lean` compares each
statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeNotions "article.tex"
