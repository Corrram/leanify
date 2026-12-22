import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The tensor comparison at a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationTensorComparisons/article.tex --lean tests/GapLocalizationTensorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationTensorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationTensorComparisons "article.tex" "fnv1a64:9fb9a764748de5da" with GapLocalizationTensorComparisons.vocabulary
