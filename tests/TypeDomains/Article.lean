import TypeDomains.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

A subset of a type as the domain and the codomain of maps, and as a type of its own.
For every claim `K`:
`claimK`, `meaningfulK` and `obligationK`. `TypeDomains/Statements.lean` compares each
statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeDomains "article.tex"
