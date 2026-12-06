import TypeQuotients.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

Quotients of a group by a normal subgroup and of a ring by an ideal, the separation axioms by their letters, and the closure as a bar.
For every claim `K`:
`claimK`, `meaningfulK` and `obligationK`. `TypeQuotients/Statements.lean` compares each
statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeQuotients "article.tex"
