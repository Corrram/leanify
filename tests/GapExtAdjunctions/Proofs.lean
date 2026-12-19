import GapExtAdjunctions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapExtAdjunctions.Proofs
open GapExtAdjunctions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A
  obtain ⟨S,a⟩ := A
  dsimp only [JFExtQForwardOf, JFExtQReverseOf]
  rw [AddEquiv.symm_apply_apply]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A
  obtain ⟨S,a⟩ := A
  dsimp only [JFExtQForwardOf, JFExtQReverseOf]
  rw [AddEquiv.apply_symm_apply]⟩

end GapExtAdjunctions.Proofs
