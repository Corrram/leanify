import TypeProducts.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

The product of two types: pairs, components, and maps on and into a product.
For every claim `K`:
`claimK`, `meaningfulK` and `obligationK`. `TypeProducts/Statements.lean` compares each
statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeProducts "article.tex"
