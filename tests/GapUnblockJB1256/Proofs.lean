import GapUnblockJB1256.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1256.Proofs
open GapUnblockJB1256 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact congrArg (fun D : PointedCone ℝ E => (D : Set E)) z.h.symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact PointedCone.subset_hull⟩

end GapUnblockJB1256.Proofs
