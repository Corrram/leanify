import GapConstantSheafTransposeRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConstantSheafTransposeRecovery.Proofs
open GapConstantSheafTransposeRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  let := S.w
  exact ((CategoryTheory.constantSheafAdj S.J S.A S.t).homEquiv S.Y S.F).symm_apply_apply S.f⟩

end GapConstantSheafTransposeRecovery.Proofs
