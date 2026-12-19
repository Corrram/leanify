import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending by zero on a disjoint union.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseDisjointSums/article.tex --lean tests/GapSparseDisjointSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseDisjointSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseDisjointSums "article.tex" "fnv1a64:d84e43e78bc10c0a" with GapSparseDisjointSums.vocabulary
