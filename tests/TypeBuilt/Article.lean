import TypeBuilt.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

The structures that a built type has from its types: a subgroup is a group, a product of groups a group, a structure named with its symbols.
For every claim `K`:
`claimK`, `meaningfulK` and `obligationK`. `TypeBuilt/Statements.lean` compares each
statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeBuilt "article.tex"
