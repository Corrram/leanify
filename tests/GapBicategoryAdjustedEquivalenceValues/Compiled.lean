import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit of an adjusted equivalence in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryAdjustedEquivalenceValues/article.tex --lean tests/GapBicategoryAdjustedEquivalenceValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryAdjustedEquivalenceValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryAdjustedEquivalenceValues "article.tex" "fnv1a64:d9b3d6866cf2d648" with GapBicategoryAdjustedEquivalenceValues.vocabulary
