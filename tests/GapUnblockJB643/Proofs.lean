import GapUnblockJB643.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB643.Proofs
open GapUnblockJB643 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.cg
  exact ProbabilityTheory.Kernel.stronglyAdapted_densityProcess z.κ z.ν z.a z.hs⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.cg
  exact fun n x => ProbabilityTheory.Kernel.densityProcess_le_one z.dom n z.a x z.s⟩

end GapUnblockJB643.Proofs
