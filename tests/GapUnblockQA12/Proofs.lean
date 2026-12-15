import GapUnblockQA12.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA12.Proofs
open GapUnblockQA12 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; exact ⟨1, by norm_num⟩, by
  unfold claim1; intros; simp [ExteriorAlgebra.exteriorPower]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; rename_i f _; exact ⟨IsLinearMap.mk' _ f, rfl⟩, by
  unfold claim2; intro _ _ _ _ _ _ _ _ _ _ _ h hh hy; obtain ⟨g, rfl⟩ : ∃ g : _ →ₗ[_] _, ⇑g = h := ⟨IsLinearMap.mk' _ hh, rfl⟩
  rw [hy]; simp [QAlin_coe]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rfl⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; rename_i f _ _ _ _; exact ⟨IsLinearMap.mk' _ f, rfl⟩, by
  unfold claim4; intro _ _ _ _ _ _ _ _ f hf _ _ _ hy; obtain ⟨g, rfl⟩ : ∃ g : _ →ₗ[_] _, ⇑g = f := ⟨IsLinearMap.mk' _ hf, rfl⟩
  rw [hy]; simp [QAlin_coe]⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; rename_i f _ _ _ h _; exact ⟨IsLinearMap.mk' _ f, rfl, h⟩, by
  unfold claim5; intro _ _ _ _ _ _ _ _ f hf x _ _ h0 hy; have h : ∃ g : _ →ₗ[_] _, ⇑g = f ∧ ∀ m, g m * g m = 0 := ⟨IsLinearMap.mk' _ hf, rfl, h0⟩
  rw [hy, dite_eq_left h, ExteriorAlgebra.lift_ι_apply]; exact congrFun h.choose_spec.1 _⟩

end GapUnblockQA12.Proofs
