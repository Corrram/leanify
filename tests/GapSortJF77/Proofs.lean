import GapSortJF77.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF77.Proofs
open GapSortJF77 Leanify.Types CategoryTheory AlgebraicGeometry

/- firstfactor -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro X Y Z f g E hE; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; intros; exact rfl, by
  unfold claim0; intro X Y Z f g E hE h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨h1, h2, h3⟩ := h; have h1 : AlgebraicGeometry.IsAffine Y := h1; have h2 : AlgebraicGeometry.IsAffine Z := h2; have e : JFPullbackCoverFirstOf f g ⟨X, E⟩ = _ := dite_eq_left rfl; delta JFPullbackCoverFirstOf at e; rw [e]; intro i; have h4 : AlgebraicGeometry.IsAffine (E.X i) := h3 i; exact inferInstanceAs (AlgebraicGeometry.IsAffine (CategoryTheory.Limits.pullback (E.f i ≫ (show AlgebraicGeometry.Scheme.Hom X Z from f)) (show AlgebraicGeometry.Scheme.Hom Y Z from g)))⟩
/- secondfactor -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro X Y Z f g E hE; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; intros; exact rfl, by
  unfold claim1; intro X Y Z f g E hE h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨h1, h2, h3⟩ := h; have h1 : AlgebraicGeometry.IsAffine X := h1; have h2 : AlgebraicGeometry.IsAffine Z := h2; have e : JFPullbackCoverSecondOf f g ⟨Y, E⟩ = _ := dite_eq_left rfl; delta JFPullbackCoverSecondOf at e; rw [e]; intro i; have h4 : AlgebraicGeometry.IsAffine (E.X i) := h3 i; exact inferInstanceAs (AlgebraicGeometry.IsAffine (CategoryTheory.Limits.pullback (show AlgebraicGeometry.Scheme.Hom X Z from f) (E.f i ≫ (show AlgebraicGeometry.Scheme.Hom Y Z from g))))⟩
/- basecover -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro X Y Z f g E hE; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; intros; exact rfl, by
  unfold claim2; intro X Y Z f g E hE h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨h1, h2, h3⟩ := h; have h2 : AlgebraicGeometry.IsAffineHom (show AlgebraicGeometry.Scheme.Hom X Z from f) := h2; have h3 : AlgebraicGeometry.IsAffineHom (show AlgebraicGeometry.Scheme.Hom Y Z from g) := h3; have e : JFPullbackCoverBaseOf f g ⟨Z, E⟩ = _ := dite_eq_left rfl; delta JFPullbackCoverBaseOf at e; rw [e]; intro i; have h4 : AlgebraicGeometry.IsAffine (E.X i) := h1 i; have : AlgebraicGeometry.IsAffine (CategoryTheory.Limits.pullback (show AlgebraicGeometry.Scheme.Hom X Z from f) (E.f i)) := AlgebraicGeometry.isAffine_of_isAffineHom (CategoryTheory.Limits.pullback.snd _ _); have : AlgebraicGeometry.IsAffine (CategoryTheory.Limits.pullback (show AlgebraicGeometry.Scheme.Hom Y Z from g) (E.f i)) := AlgebraicGeometry.isAffine_of_isAffineHom (CategoryTheory.Limits.pullback.snd _ _); exact inferInstanceAs (AlgebraicGeometry.IsAffine (CategoryTheory.Limits.pullback (CategoryTheory.Limits.pullback.snd (show AlgebraicGeometry.Scheme.Hom X Z from f) (E.f i)) (CategoryTheory.Limits.pullback.snd (show AlgebraicGeometry.Scheme.Hom Y Z from g) (E.f i))))⟩
/- basefinite -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro X Y Z f g E hE; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; intros; exact rfl, by
  unfold claim3; intro X Y Z f g E hE h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; have e : JFPullbackCoverBaseOf f g ⟨Z, E⟩ = _ := dite_eq_left rfl; delta JFPullbackCoverBaseOf at e; rw [e]; exact h⟩
/- bothfactors -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro X Y Z f g E hE F hF; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; intros; exact ⟨rfl, rfl⟩, by
  unfold claim4; intro X Y Z f g E hE F hF h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; obtain ⟨h1, h2, h3⟩ := h; have h1 : AlgebraicGeometry.IsAffine Z := h1; have e : JFPullbackCoverBothOf f g ⟨X, E⟩ ⟨Y, F⟩ = _ := dite_eq_left (⟨rfl, rfl⟩ : X = X ∧ Y = Y); delta JFPullbackCoverBothOf at e; rw [e]; rintro ⟨i, j⟩; have h4 : AlgebraicGeometry.IsAffine (E.X i) := h2 i; have h5 : AlgebraicGeometry.IsAffine (F.X j) := h3 j; exact inferInstanceAs (AlgebraicGeometry.IsAffine (CategoryTheory.Limits.pullback (E.f i ≫ (show AlgebraicGeometry.Scheme.Hom X Z from f)) (F.f j ≫ (show AlgebraicGeometry.Scheme.Hom Y Z from g))))⟩
/- bothfinite -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro X Y Z f g E hE F hF; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; intros; exact ⟨rfl, rfl⟩, by
  unfold claim5; intro X Y Z f g E hE F hF h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; obtain ⟨h1, h2⟩ := h; have : Finite E.I₀ := h1; have : Finite F.I₀ := h2; have e : JFPullbackCoverBothOf f g ⟨X, E⟩ ⟨Y, F⟩ = _ := dite_eq_left (⟨rfl, rfl⟩ : X = X ∧ Y = Y); delta JFPullbackCoverBothOf at e; rw [e]; exact inferInstanceAs (Finite (E.I₀ × F.I₀))⟩

end GapSortJF77.Proofs
