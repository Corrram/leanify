import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): square matrices over a ring indexed by a finite index set: block triangular matrices, replacing a row or a column, outer products, row equivalence, elementary row scaling, entries in a set, skew-adjoint matrices and adjoint pairs, totally nonnegative matrices and matrices in (reduced) row echelon form over a totally ordered index set.
Regenerate the pin with

    lake exe leanify prepare tests/GapMatrices3/article.tex --lean tests/GapMatrices3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMatrices3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMatrices3 "article.tex" "fnv1a64:9f3538c1bea685d8" with GapMatrices3.vocabulary
