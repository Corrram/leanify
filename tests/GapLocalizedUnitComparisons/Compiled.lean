import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit of a monoidal localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedUnitComparisons/article.tex --lean tests/GapLocalizedUnitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedUnitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedUnitComparisons "article.tex" "fnv1a64:e5c40eba3fbb51fc" with GapLocalizedUnitComparisons.vocabulary
