import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the inverse model comparison for localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseModelLocalizationRecoveries/article.tex --lean tests/GapInverseModelLocalizationRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseModelLocalizationRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseModelLocalizationRecoveries "article.tex" "fnv1a64:eedc91462360908b" with GapInverseModelLocalizationRecoveries.vocabulary
