import GapUnblockJB346.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB346.Proofs
open GapUnblockJB346 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  exact f.2.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact TemperedDistribution.derivCLM_toTemperedDistributionCLM_eq ℂ f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro x
  exact TemperedDistribution.toTemperedDistribution_dirac_eq_delta x⟩

end GapUnblockJB346.Proofs
