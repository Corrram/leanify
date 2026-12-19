import GapMatrixBiproductRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMatrixBiproductRecovery.Proofs
open GapMatrixBiproductRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c a S
  exact (CategoryTheory.Mat_.isoBiproductEmbedding S).hom_inv_id⟩

end GapMatrixBiproductRecovery.Proofs
