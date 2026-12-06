import TypeIdeals.Compiled
import Leanify.Readable
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as Lean

A subgroup, an ideal or a subring of a type that a sentence binds is a set of its elements
that is the set of one of Mathlib's (`∃ K : Subgroup G, ↑K = H`). For every claim `K`:
`claimK`, `meaningfulK` and `obligationK`. `TypeIdeals/Statements.lean` compares each
statement with the one written by hand. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_semantics TypeIdeals "article.tex"
