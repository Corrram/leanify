import GapUnblockJB1410.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1410.Proofs
open GapUnblockJB1410 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact BoundedContinuousFunction.charAlgHom_apply (he := z.he) (hL := z.hL) z.w z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ((BoundedContinuousFunction.charAlgHom z.he z.hL) z.w).continuous⟩

end GapUnblockJB1410.Proofs
