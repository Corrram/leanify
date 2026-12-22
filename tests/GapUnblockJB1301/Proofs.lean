import GapUnblockJB1301.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1301.Proofs
open GapUnblockJB1301 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact Module.Ray.map_apply z.e z.x z.hx⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact Module.Ray.map_symm z.e⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact Module.Ray.someRayVector_ray (z.e • rayOfNeZero ℝ z.x z.hx)⟩

end GapUnblockJB1301.Proofs
