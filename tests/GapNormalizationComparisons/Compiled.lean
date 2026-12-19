import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Base change and relative normalization.
Regenerate the pin with

    lake exe leanify prepare tests/GapNormalizationComparisons/article.tex --lean tests/GapNormalizationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNormalizationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNormalizationComparisons "article.tex" "fnv1a64:c99f44f9caf1bc42" with GapNormalizationComparisons.vocabulary
