import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Translating a natural transformation into a square and back.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSquareTransformationValues/article.tex --lean tests/GapTwoSquareTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSquareTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSquareTransformationValues "article.tex" "fnv1a64:55d7abf1d87d21b9" with GapTwoSquareTransformationValues.vocabulary
