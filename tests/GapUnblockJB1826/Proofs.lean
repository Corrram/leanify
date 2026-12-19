import GapUnblockJB1826.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1826.Proofs
open GapUnblockJB1826 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  let _ := z.h
  exact ⟨z.prob⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.c
  let _ := z.h
  exact (ProbabilityTheory.Kernel.ofFunOfCountable z.μ).measurable⟩

end GapUnblockJB1826.Proofs
