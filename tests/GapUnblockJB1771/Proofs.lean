import GapUnblockJB1771.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1771.Proofs
open GapUnblockJB1771 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact ((Subspace.dualAnnihilatorGci ℝ E).choice_eq _ _).trans ((Subspace.dualAnnihilatorGci ℝ E).u_l_eq z.V)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact (Subspace.dualAnnihilatorGci ℝ E).u_l_eq z.V⟩

end GapUnblockJB1771.Proofs
