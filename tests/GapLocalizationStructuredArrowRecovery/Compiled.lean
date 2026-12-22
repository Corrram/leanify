import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting structured arrows between two localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationStructuredArrowRecovery/article.tex --lean tests/GapLocalizationStructuredArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationStructuredArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationStructuredArrowRecovery "article.tex" "fnv1a64:b508031087564a61" with GapLocalizationStructuredArrowRecovery.vocabulary
