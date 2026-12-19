import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite sets on disjoint sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteSetSumOperations/article.tex --lean tests/GapFiniteSetSumOperations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteSetSumOperations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteSetSumOperations "article.tex" "fnv1a64:7fb6eadb071f6c8e" with GapFiniteSetSumOperations.vocabulary
