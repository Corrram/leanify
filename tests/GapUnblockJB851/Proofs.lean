import GapUnblockJB851.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB851.Proofs
open GapUnblockJB851 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact Affine.Simplex.point_eq_affineCombination_of_pointsWithCircumcenter z.T z.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact Affine.Simplex.circumcenter_eq_affineCombination_of_pointsWithCircumcenter z.T⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact Affine.Simplex.centroid_eq_affineCombination_of_pointsWithCircumcenter z.T _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ z
  exact Affine.Simplex.sum_reflectionCircumcenterWeightsWithCircumcenter z.h⟩

end GapUnblockJB851.Proofs
