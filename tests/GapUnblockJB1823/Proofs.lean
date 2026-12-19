import GapUnblockJB1823.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1823.Proofs
open GapUnblockJB1823 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  classical
  simp only [ProbabilityTheory.Kernel.piecewise_apply', z.hy, ↓reduceIte, ProbabilityTheory.Kernel.const_apply]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  classical
  intro h
  rw [← h]
  ext1 a
  simp only [ProbabilityTheory.Kernel.piecewise_apply, ite_self]⟩

end GapUnblockJB1823.Proofs
