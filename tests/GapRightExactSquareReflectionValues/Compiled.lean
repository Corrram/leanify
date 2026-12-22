import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reflecting pointwise right Kan extensions across an exact square.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExactSquareReflectionValues/article.tex --lean tests/GapRightExactSquareReflectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExactSquareReflectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExactSquareReflectionValues "article.tex" "fnv1a64:150a0463748046bb" with GapRightExactSquareReflectionValues.vocabulary
