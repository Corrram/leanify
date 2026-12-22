import GapUnblockJB732.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB732.Proofs
open GapUnblockJB732 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact MeasureTheory.Measure.volumeIoiPow_apply_Iio z.n z.r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact MeasureTheory.Measure.toSphere_apply_univ (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin z.n)))⟩

end GapUnblockJB732.Proofs
