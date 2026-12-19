import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Splitting dependent sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointDependentSums/article.tex --lean tests/GapDisjointDependentSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointDependentSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointDependentSums "article.tex" "fnv1a64:5584512b5f1a5b2c" with GapDisjointDependentSums.vocabulary
