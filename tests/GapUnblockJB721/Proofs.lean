import GapUnblockJB721.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB721.Proofs
open GapUnblockJB721 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact MeasureTheory.VectorMeasure.trim_measurableSet_eq z.h z.hs⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  constructor
  · intro h
    let _ := h
    exact MeasureTheory.VectorMeasure.HasProd.flip (μ := z.μ) (ν := z.ν) (B := z.B)
  · intro h
    let _ := h
    exact MeasureTheory.VectorMeasure.HasProd.flip (μ := z.ν) (ν := z.μ) (B := z.B.flip)⟩

end GapUnblockJB721.Proofs
