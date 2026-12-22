import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of two localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationComparisonEquivalences/article.tex --lean tests/GapLocalizationComparisonEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationComparisonEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationComparisonEquivalences "article.tex" "fnv1a64:b4d8fa0b4bd6df12" with GapLocalizationComparisonEquivalences.vocabulary
