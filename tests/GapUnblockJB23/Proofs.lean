import GapUnblockJB23.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB23.Proofs
open GapUnblockJB23 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro M _ _ _ _ N _ _ _ _ f ⟨e, rfl⟩; exact e.toHomeomorph.isHomeomorph⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro M _ _ _ _ N _ _ _ _ f ⟨e, rfl⟩; exact e.contMDiff, by
  unfold claim1; rintro M _ _ _ _ N _ _ _ _ f ⟨e, rfl⟩
  rw [dite_eq_left e.contMDiff]
  have kM : ∀ (g : M → M) (_ : g = id) (h : ContMDiff (QTModelOf M) (QTModelOf M) (↑(⊤ : ℕ∞)) g),
      ChartedSpace.locallyRingedSpaceMap g h = CategoryTheory.CategoryStruct.id _ := by
    rintro _ rfl _; rfl
  have kN : ∀ (g : N → N) (_ : g = id) (h : ContMDiff (QTModelOf N) (QTModelOf N) (↑(⊤ : ℕ∞)) g),
      ChartedSpace.locallyRingedSpaceMap g h = CategoryTheory.CategoryStruct.id _ := by
    rintro _ rfl _; rfl
  have h1 := ChartedSpace.locallyRingedSpace_comp (IM := QTModelOf M) (IN := QTModelOf N) (IP := QTModelOf M) e.contMDiff e.symm.contMDiff
  have h2 := ChartedSpace.locallyRingedSpace_comp (IM := QTModelOf N) (IN := QTModelOf M) (IP := QTModelOf N) e.symm.contMDiff e.contMDiff
  have : CategoryTheory.IsIso (ChartedSpace.locallyRingedSpaceMap (e : M → N) e.contMDiff) := by
    refine ⟨ChartedSpace.locallyRingedSpaceMap e.symm e.symm.contMDiff, ?_, ?_⟩
    · exact h1.symm.trans (kM _ (funext e.symm_apply_apply) _)
    · exact h2.symm.trans (kN _ (funext e.apply_symm_apply) _)
  exact AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.of_isIso _⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ _ _ _ N _ _ _ _ f; constructor
  · rintro ⟨e, rfl⟩; exact ⟨e.bijective, e.isLocalDiffeomorph⟩
  · rintro ⟨hb, h⟩; exact ⟨h.diffeomorphOfBijective hb, rfl⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y f h; have := h; exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.ofIsIso f⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X Y Z f g h; have := h.1; have := h.2; exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.comp f g⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X Y f h he; have := h; have : CategoryTheory.Epi f.base := he; exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.to_iso f⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X Y f h; have := h; exact CategoryTheory.Functor.map_isIso AlgebraicGeometry.PresheafedSpace.Γ f.op⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; exact fun X U => inferInstance⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; exact fun R X => rfl⟩

end GapUnblockJB23.Proofs
