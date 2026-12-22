import GapUnblockJB1694.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1694.Proofs
open GapUnblockJB1694 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.v (AlgebraicTopology.DoldKan.Hσ_eq_zero (X := z.X) z.q)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact AlgebraicTopology.DoldKan.Hσ_eq_zero _⟩

end GapUnblockJB1694.Proofs
