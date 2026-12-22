import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral rows and conjugated subgroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegralMatrixData/article.tex --lean tests/GapIntegralMatrixData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegralMatrixData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegralMatrixData "article.tex" "fnv1a64:c888df569cce37b7" with GapIntegralMatrixData.vocabulary
