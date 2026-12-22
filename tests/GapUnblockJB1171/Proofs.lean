import GapUnblockJB1171.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1171.Proofs
open GapUnblockJB1171 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact MeasureTheory.ComplexMeasure.integrable_rnDeriv z.c z.μ⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  let _ := z.h
  exact MeasureTheory.ComplexMeasure.singularPart_add_withDensity_rnDeriv_eq (c := z.c) (μ := z.μ)⟩

end GapUnblockJB1171.Proofs
