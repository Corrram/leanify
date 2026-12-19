import GapUnblockJB905.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB905.Proofs
open GapUnblockJB905 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ z
  exact (TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections _).mp z.F.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ z
  exact (TopCat.Presheaf.isSheaf_iff_isSheafPreservesLimitPairwiseIntersections _).mp z.F.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ z
  exact TopCat.Sheaf.interUnionPullbackConeLift_left _ _ _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ z
  exact TopCat.Sheaf.interUnionPullbackConeLift_right _ _ _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ z
  exact (TopCat.Sheaf.isLimitPullbackCone z.F (z.U z.a) (z.U z.b)).lift_self⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ z
  exact fun h ↦ (TopCat.Sheaf.isProductOfDisjoint z.F (z.U z.a) (z.U z.b) h).lift_self⟩

end GapUnblockJB905.Proofs
