import GapTensorMN2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTensorMN2.Proofs
open GapTensorMN2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; simp [Algebra.TensorProduct.tmul_mul_tmul]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact one_mul _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact mul_comm _ _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; simp [TensorProduct.smul_tmul']⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact smul_add _ _ _⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro R _ A _ _ M _ _ t a ha _ _ _ _ _ _; exact ha, by
  unfold claim5; intro R _ A _ _ M _ _ t p hp m hm e he S hS; subst he
  rw [hS]; exact ⟨1 ⊗ₜ m, Submodule.tmul_mem_baseChange_of_mem 1 (Submodule.subset_span hm), rfl⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; simp [TensorProduct.smul_tmul']⟩

end GapTensorMN2.Proofs
