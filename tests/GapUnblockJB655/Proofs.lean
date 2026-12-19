import GapUnblockJB655.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB655.Proofs
open GapUnblockJB655 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ z
  exact AlgebraicTopology.DoldKan.comp_P_eq_self_iff (X := z.X) (n := z.n) (q := z.q) (φ := z.φ)⟩

end GapUnblockJB655.Proofs
