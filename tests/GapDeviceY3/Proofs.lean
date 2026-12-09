import GapDeviceY3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceY3.Proofs
open GapDeviceY3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y R S f g hg w hf; have h : ∃ e : R ≃r S, ⇑e = f := hf; obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.apply_symm_apply w⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ A _ _ _ B _ _ _ f hf g hg w; have h : ∃ e : A ≃⋆ₐ[K] B, ⇑e = f := hf; obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm_apply_apply w⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ Y _ f hf g hg w; have h : ∃ e : X ≃ᵤ Y, ⇑e = f := hf; obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.apply_symm_apply w⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ L _ _ M _ _ f hf g hg w; have h : ∃ e : L ≃ₗ⁅K⁆ M, ⇑e = f := hf; obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm_apply_apply w⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _ Y _ f hf g hg w; have h : ∃ e : X ≃ᵈ Y, ⇑e = f := hf; obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.apply_symm_apply w⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ _ Y _ _ _ f hf g hg w; have h : ∃ e : X ≃+*o Y, ⇑e = f := hf; obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm_apply_apply w⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro K _ V _ _ W _ _ f hf g hg w; have h : ∃ e : V ≃ᵃ[K] W, ⇑e = f := hf; obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.apply_symm_apply w⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro K _ V _ _ W _ _ f hf g hg; have h : ∃ e : V ≃ᴬ[K] W, ⇑e = f := hf; obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm.continuous⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro K _ V _ _ _ U hU s hs x hx; obtain ⟨S, rfl⟩ := hU; have key : ∀ (T : Submodule K V) (hT : T.HasOrthogonalProjection), (T : Set V) = ↑S → @Submodule.reflection K V _ _ _ T hT x = x := (by intro T hT hTS; obtain rfl := SetLike.coe_injective hTS; exact Submodule.reflection_mem_subspace_eq_self hx); have h : ∃ T : Submodule K V, (T : Set V) = ↑S ∧ T.HasOrthogonalProjection := ⟨S, rfl, inferInstance⟩; rw [hs]; simp only [h, ↓reduceDIte]; exact key _ _ (Classical.choose_spec h).1⟩
end GapDeviceY3.Proofs
