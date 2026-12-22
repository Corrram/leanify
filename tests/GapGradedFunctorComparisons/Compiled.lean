import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of graded functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedFunctorComparisons/article.tex --lean tests/GapGradedFunctorComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedFunctorComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedFunctorComparisons "article.tex" "fnv1a64:0fe62dfaff1495c9" with GapGradedFunctorComparisons.vocabulary
