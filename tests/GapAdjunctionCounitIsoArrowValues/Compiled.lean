import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit as an isomorphism given an isomorphic composite.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjunctionCounitIsoArrowValues/article.tex --lean tests/GapAdjunctionCounitIsoArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjunctionCounitIsoArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjunctionCounitIsoArrowValues "article.tex" "fnv1a64:3a4f54183ce618ab" with GapAdjunctionCounitIsoArrowValues.vocabulary
