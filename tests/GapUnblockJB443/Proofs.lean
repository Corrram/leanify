import GapUnblockJB443.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB443.Proofs
open GapUnblockJB443 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let := p.s.markov
  let := p.prob
  exact inferInstanceAs (MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.Kernel.trajMeasure (X := fun i => p.s.X i) p.m p.s.κ))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let := p.s.markov
  exact ProbabilityTheory.Kernel.isProbabilityMeasure_trajFun (X := fun i => p.s.X i) p.s.κ p.n p.x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  rfl⟩

end GapUnblockJB443.Proofs
