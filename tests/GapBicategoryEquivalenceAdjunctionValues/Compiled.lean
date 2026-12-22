import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit of the adjunction associated to a bicategorical equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryEquivalenceAdjunctionValues/article.tex --lean tests/GapBicategoryEquivalenceAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryEquivalenceAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryEquivalenceAdjunctionValues "article.tex" "fnv1a64:57feddcea2b2213d" with GapBicategoryEquivalenceAdjunctionValues.vocabulary
