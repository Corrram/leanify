import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Single complexes in the derived category.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedSingleComparisons/article.tex --lean tests/GapDerivedSingleComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedSingleComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedSingleComparisons "article.tex" "fnv1a64:529d9115a4e71c5b" with GapDerivedSingleComparisons.vocabulary
