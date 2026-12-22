import GapUnblockJB682.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB682.Proofs
open GapUnblockJB682 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.mkernel
  exact congrFun (ProbabilityTheory.Kernel.lmarginalPartialTraj_self (X := fun _ : ℕ => X) (κ := z.κ) z.ab z.bc z.meas) z.x⟩

end GapUnblockJB682.Proofs
