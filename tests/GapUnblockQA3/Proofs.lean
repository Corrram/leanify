import GapUnblockQA3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA3.Proofs
open GapUnblockQA3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact AffineSubspace.mem_perpBisector_iff_dist_eq.1 h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; simpa [dist_eq_norm] using AffineSubspace.mem_perpBisector_iff_dist_eq.1 h⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro V _ _ P _ _ z _; refine ⟨⟨z, subset_affineSpan ℝ _ rfl⟩, ?_⟩; have e : (affineSpan ℝ ({z} : Set _)).direction = ⊥ := by rw [direction_affineSpan, vectorSpan_singleton]
  change (affineSpan ℝ ({z} : Set _)).direction.HasOrthogonalProjection; rw [e]; infer_instance, by
  unfold claim2; intros; exact QAproj_singleton _ _⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro V _ _ z _; refine ⟨⟨z, subset_affineSpan ℝ _ rfl⟩, ?_⟩; have e : (affineSpan ℝ ({z} : Set _)).direction = ⊥ := by rw [direction_affineSpan, vectorSpan_singleton]
  change (affineSpan ℝ ({z} : Set _)).direction.HasOrthogonalProjection; rw [e]; infer_instance, by
  unfold claim3; intros; exact QAproj_singleton _ _⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro V _ _ P _ _ z; refine ⟨⟨z, subset_affineSpan ℝ _ rfl⟩, ?_⟩; have e : (affineSpan ℝ ({z} : Set _)).direction = ⊥ := by rw [direction_affineSpan, vectorSpan_singleton]
  change (affineSpan ℝ ({z} : Set _)).direction.HasOrthogonalProjection; rw [e]; infer_instance, by
  unfold claim4; intros; exact QArefl_singleton _⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro V _ _ z; refine ⟨⟨z, subset_affineSpan ℝ _ rfl⟩, ?_⟩; have e : (affineSpan ℝ ({z} : Set _)).direction = ⊥ := by rw [direction_affineSpan, vectorSpan_singleton]
  change (affineSpan ℝ ({z} : Set _)).direction.HasOrthogonalProjection; rw [e]; infer_instance, by
  unfold claim5; intros; exact QArefl_singleton _⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rename_i h _; exact ⟨h, h⟩, by
  unfold claim6; intros; rfl⟩

end GapUnblockQA3.Proofs
