import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing group homology and derived functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupDerivedComparisons/article.tex --lean tests/GapGroupDerivedComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupDerivedComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupDerivedComparisons "article.tex" "fnv1a64:b42f360384e7cfc0" with GapGroupDerivedComparisons.vocabulary
