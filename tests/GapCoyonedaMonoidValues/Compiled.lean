import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Postcomposition in commutative monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaMonoidValues/article.tex --lean tests/GapCoyonedaMonoidValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaMonoidValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaMonoidValues "article.tex" "fnv1a64:7359ee357ccb1552" with GapCoyonedaMonoidValues.vocabulary
