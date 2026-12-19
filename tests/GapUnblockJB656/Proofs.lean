import GapUnblockJB656.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB656.Proofs
open GapUnblockJB656 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ z
  exact AlgebraicTopology.DoldKan.hσ'_eq_zero (X := z.X) z.h rfl⟩

end GapUnblockJB656.Proofs
