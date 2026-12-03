import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): classes that are properties of a type (`sequential`, `$T_3$`,
`quasi-sober`, `well-founded`), kinds of structure (`semiring`, `boolean ring`, `uniform
space`, `GCD monoid`), properties of subsets (`path-connected`, `$G_\delta$`, `meagre`), of
elements (`self-adjoint`, `normal`) and of maps (`open embedding`, `quotient map`, `proper
map`, `local homeomorphism`), and notions (`connected component of`, `greatest common divisor
of`). Regenerate the pin with

    lake exe leanify prepare tests/GapTypes/article.tex --lean tests/GapTypes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypes "article.tex" "fnv1a64:102d2791eaad709a" with GapTypes.vocabulary
