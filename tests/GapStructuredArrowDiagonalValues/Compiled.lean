import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The components of a structured arrow over the diagonal.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredArrowDiagonalValues/article.tex --lean tests/GapStructuredArrowDiagonalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredArrowDiagonalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredArrowDiagonalValues "article.tex" "fnv1a64:69406d2c38d5eecd" with GapStructuredArrowDiagonalValues.vocabulary
