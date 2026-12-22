import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalence from the inverse triangle identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseTriangleEquivalenceValues/article.tex --lean tests/GapInverseTriangleEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseTriangleEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseTriangleEquivalenceValues "article.tex" "fnv1a64:90be039273544984" with GapInverseTriangleEquivalenceValues.vocabulary
