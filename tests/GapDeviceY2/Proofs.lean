import GapDeviceY2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceY2.Proofs
open GapDeviceY2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y σ hσ f hf τ hτ x; rw [hτ]; simp only [hf, ↓reduceDIte]; have hp : permOf σ = Equiv.ofBijective σ hσ := (by simp [permOf, hσ]); rw [hp]; classical exact Equiv.Perm.extendDomain_apply_image (Equiv.ofBijective σ hσ) (Equiv.ofInjective f hf) x⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ V _ _ f ⟨e, he, hm⟩; exact ⟨e, he, LinearEquiv.transvections_subset_dilatransvections hm⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ V _ _ f ⟨e, he, _⟩; subst he; exact e.toLinearMap.isLinear⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ Y _ f _ ⟨e, he, hc⟩; subst he; exact hc.1⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i T S hS x y hT; have h : ∃ φ : _ →ₗ[_] _, ⇑φ = T := ⟨hT.mk' T, rfl⟩; obtain rfl : S = _ := funext hS; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = φ at he ⊢; subst he; exact LinearMap.adjoint_inner_left φ x y⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i A T hT; have hT' : T = ⇑(Matrix.toLin' A) := funext fun a => funext (hT a); subst hT'; have h : ∃ φ : _ →ₗ[_] _, ⇑φ = ⇑(Matrix.toLin' A) := ⟨_, rfl⟩; simp only [h, ↓reduceDIte]; rw [show Classical.choose h = Matrix.toLin' A from LinearMap.coe_injective (Classical.choose_spec h), LinearMap.toMatrix'_toLin']⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i φ hφ; obtain rfl : φ = _ := funext hφ; split; exact AlgEquiv.bijective _; exact Function.bijective_id⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i p r; exact congrArg (fun n : ℕ => (n : ℝ)) (Polynomial.natDegree_taylor p r)⟩
end GapDeviceY2.Proofs
