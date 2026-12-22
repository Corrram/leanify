import GapUnblockJB596.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB596.Proofs
open GapUnblockJB596 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let _ := p.markov
  exact ProbabilityTheory.Kernel.indepSet_iff_measure_inter_eq_mul p.hs p.ht p.k p.μ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact ⟨fun h => ProbabilityTheory.Kernel.Indep.symm h, fun h => ProbabilityTheory.Kernel.Indep.symm h⟩⟩

end GapUnblockJB596.Proofs
