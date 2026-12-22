import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Returning from opposite complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnopComplexComparisons/article.tex --lean tests/GapUnopComplexComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnopComplexComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnopComplexComparisons "article.tex" "fnv1a64:be52e75bd50ed2fe" with GapUnopComplexComparisons.vocabulary
