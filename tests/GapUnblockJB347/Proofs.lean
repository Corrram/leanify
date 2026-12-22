import GapUnblockJB347.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB347.Proofs
open GapUnblockJB347 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact SchwartzMap.fourier_convolution (ContinuousLinearMap.lsmul ℂ ℂ) p.1 p.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm_apply_apply f⟩

end GapUnblockJB347.Proofs
