import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left inverse relation in the path presentation of a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationLeftInverseReduction/article.tex --lean tests/GapLocalizationLeftInverseReduction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationLeftInverseReduction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationLeftInverseReduction "article.tex" "fnv1a64:3de1730f2e05d11d" with GapLocalizationLeftInverseReduction.vocabulary
