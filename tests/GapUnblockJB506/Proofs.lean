import GapUnblockJB506.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB506.Proofs
open GapUnblockJB506 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let _ := p.irr
  exact ProbabilityTheory.Kernel.isIrreducible_of_le_measure p.le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact (ProbabilityTheory.Kernel.isProper_iff_inter_eq_indicator_mul p.le).mp p.proper p.ha p.hc p.x⟩

end GapUnblockJB506.Proofs
