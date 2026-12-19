import GapUnblockJB501.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB501.Proofs
open GapUnblockJB501 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let _ := p.rule
  exact ProbabilityTheory.bayesRisk_le_avgRisk p.loss p.P p.k p.prior⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let _ := p.prob
  exact ProbabilityTheory.bayesRisk_le_minimaxRisk p.loss p.P p.prior⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let _ := p.obs
  let _ := p.prob
  exact ProbabilityTheory.riskIncrease_lt_top (P := p.P) (π := p.prior) (y := p.y) p.meas p.finite⟩

end GapUnblockJB501.Proofs
