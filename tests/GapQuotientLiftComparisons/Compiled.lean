import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of a descended functor with the original.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientLiftComparisons/article.tex --lean tests/GapQuotientLiftComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientLiftComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientLiftComparisons "article.tex" "fnv1a64:37b0bc9af0d63bf7" with GapQuotientLiftComparisons.vocabulary
