import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Fixed denominators in localizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddLocalizationOrderComparisons/article.tex --lean tests/GapAddLocalizationOrderComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddLocalizationOrderComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddLocalizationOrderComparisons "article.tex" "fnv1a64:a5d64a43164fe0ee" with GapAddLocalizationOrderComparisons.vocabulary
