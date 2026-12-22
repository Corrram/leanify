import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the forward model comparison for localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapForwardModelLocalizationRecoveries/article.tex --lean tests/GapForwardModelLocalizationRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapForwardModelLocalizationRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapForwardModelLocalizationRecoveries "article.tex" "fnv1a64:22ac25a46ab0d462" with GapForwardModelLocalizationRecoveries.vocabulary
