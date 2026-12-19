import GapUnblockJB1197.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1197.Proofs
open GapUnblockJB1197 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ _ _ z
  exact MeasureTheory.Measure.haar.chaar_mem_clPrehaar z.L z.U⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ _ _ z
  exact isClosed_closure⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ _ _ z
  exact isClosed_closure⟩

end GapUnblockJB1197.Proofs
