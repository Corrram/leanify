import GapUnblockJB22.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB22.Proofs
open GapUnblockJB22 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; exact fun X => rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; exact fun X => rfl⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y f h; have := h; exact AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.of_isIso f⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y Z f g h; have := h.1; have := h.2; exact AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.comp f g⟩
open CategoryTheory AlgebraicGeometry in
/-- An open immersion that is onto is an isomorphism. -/
theorem lrs_iso {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) (hf : LocallyRingedSpace.IsOpenImmersion f)
    (he : Epi (LocallyRingedSpace.forgetToTop.map f)) : IsIso f := by
  have : SheafedSpace.IsOpenImmersion f.toShHom := hf
  have : Epi f.toShHom.hom.base := he
  have : IsIso (LocallyRingedSpace.forgetToSheafedSpace.map f) := SheafedSpace.IsOpenImmersion.to_iso f.toShHom
  exact isIso_of_reflects_iso f LocallyRingedSpace.forgetToSheafedSpace
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; exact fun X Y f hf he => lrs_iso f hf he⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X Y f h; have := h; exact AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.mono f⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X Y f h; have := h; exact CategoryTheory.Functor.map_isIso AlgebraicGeometry.LocallyRingedSpace.Γ f.op⟩
open CategoryTheory AlgebraicGeometry in
theorem lrs_stalk {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) (hf : LocallyRingedSpace.IsOpenImmersion f) (x : X) :
    IsIso (f.stalkMap x) := by
  have : SheafedSpace.IsOpenImmersion f.toShHom := hf
  exact SheafedSpace.IsOpenImmersion.stalk_iso f.toShHom x
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; exact fun X Y f h x => lrs_stalk f h x⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X Y f h x
  have := lrs_stalk f h x
  have e := AlgebraicGeometry.LocallyRingedSpace.residue_comp_residueFieldMap_eq_stalkMap_comp_residue f x
  refine (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).2 ⟨RingHom.injective _, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := X.residue_surjective x y
  obtain ⟨w, rfl⟩ := (CategoryTheory.ConcreteCategory.bijective_of_isIso (f.stalkMap x)).2 z
  exact ⟨_, (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm.trans ((congrArg (fun g => (CategoryTheory.ConcreteCategory.hom g) w) e).trans (CategoryTheory.ConcreteCategory.comp_apply _ _ _))⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; exact fun X x => inferInstance⟩
open CategoryTheory AlgebraicGeometry in
/-- The map from a ring to its localization at a prime ideal is an epimorphism. -/
theorem epi_stalk (R : CommRingCat.{0}) (x : PrimeSpectrum.Top R) : Epi (StructureSheaf.toStalk R x) :=
  ⟨fun _ _ e => CommRingCat.hom_ext (IsLocalization.ringHom_ext x.asIdeal.primeCompl (congrArg CommRingCat.Hom.hom e))⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X x h
  have := h
  have : CategoryTheory.IsIso (X.toΓSpec.stalkMap x) := lrs_stalk _ (AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.of_isIso _) x
  have : CategoryTheory.IsIso (X.toΓSpecSheafedSpace.hom.stalkMap x) := this
  have e := X.toStalk_stalkMap_toΓSpec x
  have : CategoryTheory.Epi (X.presheaf.Γgerm x) := by
    rw [← e]
    exact @CategoryTheory.epi_comp _ _ _ _ _ _ (epi_stalk _ _) _ (@CategoryTheory.IsIso.epi_of_iso _ _ _ _ _ this)
  exact CategoryTheory.epi_comp (X.presheaf.Γgerm x) (X.residue x)⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; exact fun X Y f h => h⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X Y f h; have : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace.map f) := h; exact CategoryTheory.isIso_of_reflects_iso f AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R S f h; have := h; exact CategoryTheory.Functor.map_isIso AlgebraicGeometry.Spec.toLocallyRingedSpace f.op⟩
open CategoryTheory in
/-- The unit of a reflection at an object of the full subcategory is an isomorphism. -/
theorem unit_iso {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G) [G.Full] [G.Faithful] (Y : D) :
    IsIso (h.unit.app (G.obj Y)) :=
  isIso_of_comp_hom_eq_id (G.map (h.counit.app Y)) (h.right_triangle_components Y)
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro _ R rfl
  exact unit_iso AlgebraicGeometry.ΓSpec.locallyRingedSpaceAdjunction (Opposite.op R)⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; rintro X Y f ⟨rfl, rfl⟩
  have e : f = CategoryTheory.CategoryStruct.id _ := AlgebraicGeometry.LocallyRingedSpace.emptyIsInitial.hom_ext _ _
  rw [e]; infer_instance⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; exact fun X Y f g => ⟨fun a b e => CategoryTheory.Limits.Cofork.IsColimit.hom_ext (AlgebraicGeometry.LocallyRingedSpace.coequalizerCoforkIsColimit f g) e⟩⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; exact fun X U => inferInstance⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; rintro X _ rfl
  exact lrs_iso _ inferInstance ((TopCat.epi_iff_surjective _).2 fun x => ⟨⟨x, trivial⟩, rfl⟩)⟩

end GapUnblockJB22.Proofs
