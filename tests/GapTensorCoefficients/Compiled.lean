import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coefficients after scalar extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorCoefficients/article.tex --lean tests/GapTensorCoefficients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorCoefficients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorCoefficients "article.tex" "fnv1a64:032d80bbbdeaa8d9" with GapTensorCoefficients.vocabulary
