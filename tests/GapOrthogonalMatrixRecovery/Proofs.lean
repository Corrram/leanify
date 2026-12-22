import GapOrthogonalMatrixRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOrthogonalMatrixRecovery.Proofs
open GapOrthogonalMatrixRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.z
  let := S.h
  let := S.a
  let := S.b
  exact (S.o.matrixDecomposition (f := S.f) (g := S.g)).symm_apply_apply S.x⟩

end GapOrthogonalMatrixRecovery.Proofs
