import GapSortJF76.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF76.Proofs
open GapSortJF76 Leanify.Types CategoryTheory AlgebraicGeometry

/- pullbackfinite -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro X Y f E hE; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; intros; exact rfl, by
  unfold claim0; intro X Y f E hE h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; have e : JFOpenCoverPullbackOf ⟨Y, E⟩ f = _ := dite_eq_left rfl; delta JFOpenCoverPullbackOf at e; rw [e]; exact h⟩
/- pullbackaffine -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro X Y f E hE; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; intros; exact rfl, by
  unfold claim1; intro X Y f E hE h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨h1, h2⟩ := h; have e : JFOpenCoverPullbackOf ⟨Y, E⟩ f = _ := dite_eq_left rfl; delta JFOpenCoverPullbackOf at e; rw [e]; have h1 : AlgebraicGeometry.IsAffineHom (show AlgebraicGeometry.Scheme.Hom X Y from f) := h1; intro i; have : AlgebraicGeometry.IsAffine (E.X i) := h2 i; have : AlgebraicGeometry.IsAffine (CategoryTheory.Limits.pullback (show AlgebraicGeometry.Scheme.Hom X Y from f) (E.f i)) := AlgebraicGeometry.isAffine_of_isAffineHom (CategoryTheory.Limits.pullback.snd _ _); exact this⟩
/- addedmember -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro X Y f E hE F hF; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; intro h; exact ⟨rfl, h⟩, by
  unfold claim2; intro X Y f E hE F hF h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨h, rfl⟩ := h; have h : AlgebraicGeometry.IsOpenImmersion (show AlgebraicGeometry.Scheme.Hom X Y from f) := h; have e : JFOpenCoverAddOf ⟨Y, E⟩ f = _ := dite_eq_left (⟨rfl, h⟩ : Y = Y ∧ _); delta JFOpenCoverAddOf at e; rw [e]; exact ⟨rfl, ⟨{ s₀ := some, h₀ := fun x => 𝟙 _, w₀ := fun x => CategoryTheory.Category.id_comp _ }⟩⟩⟩
/- pullbackfiner -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro X Y f E hE F hF G hG H hH; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; intros; exact ⟨rfl, fun _ => rfl⟩, by
  unfold claim3; intro X Y f E hE F hF G hG H hH h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, F⟩ := F; replace hF := hF.symm; subst hF; obtain ⟨⟨_, ⟨a⟩⟩, rfl, rfl⟩ := h; have a : E ⟶ F := a; have e : JFOpenCoverPullbackOf ⟨Y, E⟩ f = _ := dite_eq_left rfl; delta JFOpenCoverPullbackOf at e; rw [e]; have e2 : JFOpenCoverPullbackOf ⟨Y, F⟩ f = _ := dite_eq_left rfl; delta JFOpenCoverPullbackOf at e2; rw [e2]; let g : AlgebraicGeometry.Scheme.Hom X Y := f; exact ⟨rfl, ⟨{ s₀ := a.s₀, h₀ := fun i => CategoryTheory.Limits.pullback.lift (CategoryTheory.Limits.pullback.fst g (E.f i)) (CategoryTheory.Limits.pullback.snd g (E.f i) ≫ a.h₀ i) (CategoryTheory.Limits.pullback.condition.trans ((congrArg (CategoryTheory.Limits.pullback.snd g (E.f i) ≫ ·) (a.w₀ i).symm).trans (CategoryTheory.Category.assoc _ _ _).symm)), w₀ := fun i => CategoryTheory.Limits.pullback.lift_fst _ _ _ }⟩⟩⟩
/- singlemember -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro X Y f h; exact h, by
  unfold claim4; intro X Y f h; have e : JFOpenCoverSingleOf f = _ := dite_eq_left h; delta JFOpenCoverSingleOf at e; rw [e]; exact inferInstanceAs (Finite PUnit)⟩
/- singleaffine -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro X Y f h; exact h.1, by
  unfold claim5; intro X Y f h; obtain ⟨h, h2⟩ := h; have e : JFOpenCoverSingleOf f = _ := dite_eq_left h; delta JFOpenCoverSingleOf at e; rw [e]; exact fun _ => h2⟩
/- pushforwardaffine -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro X Y f E hE h; exact ⟨hE, h.1⟩, by
  unfold claim6; intro X Y f E hE h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨h, h2⟩ := h; have e : JFOpenCoverPushforwardOf ⟨X, E⟩ f = _ := dite_eq_left (⟨rfl, h⟩ : X = X ∧ _); delta JFOpenCoverPushforwardOf at e; rw [e]; exact h2⟩
/- restrictionfinite -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro X E hE U hU; intros; exact hE.trans hU.symm, by
  unfold claim7; intro X E hE U hU h; obtain ⟨_, E⟩ := E; replace hE := hE.symm; subst hE; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; have e : JFOpenCoverRestrictOf ⟨X, E⟩ ⟨X, U⟩ = _ := dite_eq_left rfl; delta JFOpenCoverRestrictOf at e; rw [e]; exact h⟩

end GapSortJF76.Proofs
