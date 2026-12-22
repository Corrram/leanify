import GapUnblockJB446.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB446.Proofs
open GapUnblockJB446 Leanify.Types

attribute [local instance] JBRealCodedKernelOf.std JBRealCodedKernelOf.ne
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p a
  simp only [ProbabilityTheory.Kernel.borelMarkovFromReal_apply, p.supp a, ↓reduceIte]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let := p.prob
  exact inferInstanceAs (ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.borelMarkovFromReal p.Y p.η))⟩

end GapUnblockJB446.Proofs
