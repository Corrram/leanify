import GapUnblockJB409.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB409.Proofs
open GapUnblockJB409 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  funext w
  symm
  rw [Real.Lp.fourierTransform_apply, Real.fourier_eq, Fourier.fourierIntegral_def]
  simp [mul_comm]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  exact Real.zero_at_infty_fourier (f : ℝ → ℂ)⟩

end GapUnblockJB409.Proofs
