import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fixed denominators in localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationOrderComparisons/article.tex --lean tests/GapLocalizationOrderComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationOrderComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationOrderComparisons "article.tex" "fnv1a64:319b74c1ea810264" with GapLocalizationOrderComparisons.vocabulary
