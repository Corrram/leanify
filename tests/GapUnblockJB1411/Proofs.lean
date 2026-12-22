import GapUnblockJB1411.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1411.Proofs
open GapUnblockJB1411 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact map_mul (BoundedContinuousFunction.charAlgHom z.he z.hL) _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact map_neg (BoundedContinuousFunction.charAlgHom z.he z.hL) _⟩

end GapUnblockJB1411.Proofs
