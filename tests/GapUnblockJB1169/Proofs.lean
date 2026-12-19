import GapUnblockJB1169.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1169.Proofs
open GapUnblockJB1169 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.h
  let _ := z.k
  exact MeasureTheory.Measure.toJordanDecomposition_toSignedMeasure_sub⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact (MeasureTheory.SignedMeasure.toJordanDecompositionEquiv X).apply_symm_apply z.j⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  rfl⟩

end GapUnblockJB1169.Proofs
