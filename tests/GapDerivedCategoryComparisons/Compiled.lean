import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring homology through the derived category.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedCategoryComparisons/article.tex --lean tests/GapDerivedCategoryComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedCategoryComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedCategoryComparisons "article.tex" "fnv1a64:e381b3062019df36" with GapDerivedCategoryComparisons.vocabulary
