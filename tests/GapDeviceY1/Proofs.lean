import GapDeviceY1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceY1.Proofs
open GapDeviceY1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ f hf hs; exact ⟨StrictMono.orderIsoOfSurjective f hf hs, rfl⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ Y _ f hf; exact ⟨OrderEmbedding.ofStrictMono f hf, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ Y _ f ⟨e, he⟩; subst he; exact e.measurableEmbedding⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro G _ H _ f ⟨⟨φ, hφ⟩, hb⟩; subst hφ; exact ⟨MulEquiv.ofBijective φ hb, rfl⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro A _ B _ f ⟨e, he⟩; subst he; exact e.injective⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ V _ _ W _ _ f ⟨e, he⟩; subst he; exact e.toLinearMap.isLinear⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro K _ V _ _ W _ _ f ⟨e, he⟩; subst he; exact e.continuous⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro K _ V _ _ W _ _ f hf g hg w; have h : ∃ e : V ≃ₗ[K] W, ⇑e = f := (by exact hf); obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.apply_symm_apply w⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro K _ V _ _ W _ _ f hf g hg; have h : ∃ e : V ≃L[K] W, ⇑e = f := (by exact hf); obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm.continuous⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro K _ A _ _ B _ _ f hf g hg w; have h : ∃ e : A ≃ₐ[K] B, ⇑e = f := (by obtain ⟨⟨φ, hφ⟩, hb⟩ := hf; subst hφ; exact ⟨AlgEquiv.ofBijective φ hb, rfl⟩); obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm_apply_apply w⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ S _ f hf g hg w; have h : ∃ e : R ≃+* S, ⇑e = f := (by obtain ⟨⟨φ, hφ⟩, hb⟩ := hf; subst hφ; exact ⟨RingEquiv.ofBijective φ hb, rfl⟩); obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm_apply_apply w⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro A _ B _ f hf g hg w; have h : ∃ e : A ≃+ B, ⇑e = f := (by exact hf); obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.apply_symm_apply w⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro G _ H _ f hf g hg w; have h : ∃ e : G ≃* H, ⇑e = f := (by exact hf); obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm_apply_apply w⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ _ Y _ f hf g hg; have h : ∃ e : X ≃ₜ Y, ⇑e = f := (by exact ⟨hf.homeomorph f, rfl⟩); obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm.continuous⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ _ Y _ f hf g hg; have h : ∃ e : X ≃ᵐ Y, ⇑e = f := (by exact hf); obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm.measurable⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ _ Y _ f hf g hg; have h : ∃ e : X ≃ᵢ Y, ⇑e = f := (by obtain ⟨hi, hb⟩ := hf; exact ⟨IsometryEquiv.mk (Equiv.ofBijective f hb) hi, rfl⟩); obtain rfl : g = _ := funext hg; simp only [h, ↓reduceDIte]; have he := Classical.choose_spec h; generalize Classical.choose h = e at he ⊢; subst he; exact e.symm.isometry⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rename_i φ hφ; obtain rfl : φ = _ := funext hφ; split; exact RingEquiv.bijective _; exact Function.bijective_id⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i φ hφ; obtain rfl : φ = _ := funext hφ; split; exact RingEquiv.bijective _; exact Function.bijective_id⟩

end GapDeviceY1.Proofs
