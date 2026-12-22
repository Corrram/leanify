import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reflecting pointwise left Kan extensions across an exact square.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExactSquareReflectionValues/article.tex --lean tests/GapLeftExactSquareReflectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExactSquareReflectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExactSquareReflectionValues "article.tex" "fnv1a64:b9546b535473ce7e" with GapLeftExactSquareReflectionValues.vocabulary
