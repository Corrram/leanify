import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a commutative monoid object through a lax braided functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommutativeMonoidBraidedEvaluation/article.tex --lean tests/GapCommutativeMonoidBraidedEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommutativeMonoidBraidedEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommutativeMonoidBraidedEvaluation "article.tex" "fnv1a64:d26dc53410de20b9" with GapCommutativeMonoidBraidedEvaluation.vocabulary
