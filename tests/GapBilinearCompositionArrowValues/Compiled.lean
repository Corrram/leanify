import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The bilinear composition map on a pair of arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapBilinearCompositionArrowValues/article.tex --lean tests/GapBilinearCompositionArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBilinearCompositionArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBilinearCompositionArrowValues "article.tex" "fnv1a64:5ce9108b31b5d4e3" with GapBilinearCompositionArrowValues.vocabulary
