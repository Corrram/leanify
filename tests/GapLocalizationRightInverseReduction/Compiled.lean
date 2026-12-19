import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right inverse relation in the path presentation of a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationRightInverseReduction/article.tex --lean tests/GapLocalizationRightInverseReduction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationRightInverseReduction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationRightInverseReduction "article.tex" "fnv1a64:e00b7b3beea712a9" with GapLocalizationRightInverseReduction.vocabulary
