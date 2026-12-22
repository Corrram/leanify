import GapUnblockJB1251.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1251.Proofs
open GapUnblockJB1251 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.dim
  let _ := z.ori
  let o : Orientation ℝ E (Fin 2) := EuclideanGeometry.o
  exact o.rotation_symm z.θ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.dim
  let _ := z.ori
  let o : Orientation ℝ E (Fin 2) := EuclideanGeometry.o
  exact o.rotation_neg_orientation_eq_neg z.θ⟩

end GapUnblockJB1251.Proofs
