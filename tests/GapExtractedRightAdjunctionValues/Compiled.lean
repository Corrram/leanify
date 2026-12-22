import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The chosen right adjunction in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtractedRightAdjunctionValues/article.tex --lean tests/GapExtractedRightAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtractedRightAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtractedRightAdjunctionValues "article.tex" "fnv1a64:23b652525c8bb807" with GapExtractedRightAdjunctionValues.vocabulary
