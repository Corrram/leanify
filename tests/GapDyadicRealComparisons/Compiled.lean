import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embedding dyadic numbers in the reals.
Regenerate the pin with

    lake exe leanify prepare tests/GapDyadicRealComparisons/article.tex --lean tests/GapDyadicRealComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDyadicRealComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDyadicRealComparisons "article.tex" "fnv1a64:623d7979ed73fff6" with GapDyadicRealComparisons.vocabulary
