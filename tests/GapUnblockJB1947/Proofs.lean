import GapUnblockJB1947.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1947.Proofs
open GapUnblockJB1947 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact map_mul (AbsoluteValue.comp z.v z.h) _ _⟩

end GapUnblockJB1947.Proofs
