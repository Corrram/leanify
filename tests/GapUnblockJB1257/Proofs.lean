import GapUnblockJB1257.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1257.Proofs
open GapUnblockJB1257 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact PointedCone.IsSimplicial.hull z.hs z.hi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ⟨z.s, z.hs, z.hi, z.h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact PointedCone.hull_le_span ℝ z.s⟩

end GapUnblockJB1257.Proofs
