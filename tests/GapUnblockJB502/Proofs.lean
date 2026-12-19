import GapUnblockJB502.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB502.Proofs
open GapUnblockJB502 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let _ := p.sb
  let _ := p.ne
  let _ := p.obs
  let _ := p.prob
  exact p.min.isBayesEstimator p.meas⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let _ := p.sb
  let _ := p.ne
  let _ := p.obs
  let _ := p.prob
  exact p.min.avgRisk_eq_lintegral_iInf p.meas⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let _ := p.sb
  let _ := p.ne
  let _ := p.obs
  let _ := p.prob
  exact p.min.isBayesEstimator p.meas⟩

end GapUnblockJB502.Proofs
