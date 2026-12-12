import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Tensor products of three modules over a commutative ring (batch TN, 2026-12-10): the reassociation of (M ⊗ N) ⊗ P and M ⊗ (N ⊗ P) both ways, the left and the right factor exchange, of modules, algebras and vector spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorTN2/article.tex --lean tests/GapTensorTN2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorTN2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorTN2 "article.tex" "fnv1a64:e514c648841b26ca" with GapTensorTN2.vocabulary
