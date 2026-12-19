import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit constraints in a localized tensor category.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedTensorUnits/article.tex --lean tests/GapLocalizedTensorUnits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedTensorUnits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedTensorUnits "article.tex" "fnv1a64:ff2d74157cad90b9" with GapLocalizedTensorUnits.vocabulary
