import GapUnblockJB444.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB444.Proofs
open GapUnblockJB444 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let := p.s.markov
  exact ProbabilityTheory.Kernel.isProjectiveLimit_trajFun (X := fun i => p.s.X i) p.s.κ p.n p.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let := p.s.markov
  rw [← ProbabilityTheory.Kernel.map_apply _ (measurable_pi_apply (p.n + 1)), ProbabilityTheory.Kernel.map_traj_succ_self]⟩

end GapUnblockJB444.Proofs
