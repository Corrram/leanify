import GapUnblockJB1196.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1196.Proofs
open GapUnblockJB1196 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ _ _ z
  exact (MeasureTheory.Measure.haar.addCHaar_self z.K).trans (MeasureTheory.Measure.haar.chaar_self z.L).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ _ _ z
  exact MeasureTheory.Measure.haar.addCHaar_mem_clAddPrehaar z.K z.V⟩

end GapUnblockJB1196.Proofs
