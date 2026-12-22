import GapSortJF58.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF58.Proofs
open GapSortJF58 Leanify.Types CategoryTheory AlgebraicGeometry

/- tildequasi -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ M N; exact inferInstanceAs (SheafOfModules.IsQuasicoherent (AlgebraicGeometry.tilde (R := CommRingCat.of R) M))⟩
/- tildeiso -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X R _ M N P hP h; subst h; exact ⟨fun ⟨_, ⟨i⟩⟩ => ⟨(AlgebraicGeometry.tilde.fullyFaithfulFunctor (R := CommRingCat.of R)).preimageIso i⟩, fun ⟨i⟩ => ⟨rfl, ⟨(AlgebraicGeometry.tilde.functor (CommRingCat.of R)).mapIso i⟩⟩⟩⟩
/- directimageiso -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; simp_all, by
  unfold claim2; intro X Y f M hM N hN P hP h; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; obtain ⟨_, N⟩ := N; replace hN := hN.symm; subst hN; obtain ⟨⟨_, ⟨i⟩⟩, rfl⟩ := h; have e : JFModulesPushforwardOf ⟨X, M⟩ f = ⟨Y, (AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj M⟩ := dite_eq_left rfl; delta JFModulesPushforwardOf at e; have e2 : JFModulesPushforwardOf ⟨X, N⟩ f = ⟨Y, (AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj N⟩ := dite_eq_left rfl; delta JFModulesPushforwardOf at e2; rw [e, e2]; exact ⟨rfl, ⟨(AlgebraicGeometry.Scheme.Modules.pushforward _).mapIso i⟩⟩⟩
/- directimagesections -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro X Y f M hM N hN P hP U hU V hV; exact ⟨⟨hM, fun _ => hU⟩, fun _ => ⟨hU.trans hP.symm, hV.trans hM.symm⟩⟩, by
  unfold claim3; intro X Y f M hM N hN P hP U hU V hV h; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨rfl, rfl⟩ := h; have e : JFModulesPushforwardOf ⟨X, M⟩ f = ⟨Y, (AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj M⟩ := dite_eq_left rfl; delta JFModulesPushforwardOf at e; have e2 : JFOpenPreimageOf ⟨Y, U⟩ f = ⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ U⟩ := dite_eq_left rfl; delta JFOpenPreimageOf at e2; rw [e, e2]; have e3 : JFModulesSectionsOf ⟨Y, ((AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj M)⟩ ⟨Y, U⟩ = _ := dite_eq_left rfl; delta JFModulesSectionsOf at e3; have e4 : JFModulesSectionsOf ⟨X, M⟩ ⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ U⟩ = _ := dite_eq_left rfl; delta JFModulesSectionsOf at e4; exact e3.trans e4.symm⟩
/- inversedirect -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; simp_all, by
  unfold claim4; intro X Y f M hM N hN P hP h; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; obtain ⟨hf, rfl⟩ := h; have hf : AlgebraicGeometry.IsOpenImmersion (show AlgebraicGeometry.Scheme.Hom X Y from f) := hf; have e : JFModulesPushforwardOf ⟨X, M⟩ f = ⟨Y, (AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj M⟩ := dite_eq_left rfl; delta JFModulesPushforwardOf at e; rw [e]; have e2 : JFModulesPullbackOf ⟨Y, ((AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj M)⟩ f = ⟨X, (AlgebraicGeometry.Scheme.Modules.pullback (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj ((AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj M)⟩ := dite_eq_left rfl; delta JFModulesPullbackOf at e2; rw [e2]; exact ⟨rfl, ⟨(AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback _).symm.app _ ≪≫ (AlgebraicGeometry.Scheme.Modules.restrictFunctorAdjCounitIso _).app M⟩⟩⟩
/- directcomposite -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; simp_all, by
  unfold claim5; intro X Y Z f g M hM N hN Q hQ P hP h; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; obtain ⟨rfl, rfl⟩ := h; have e : JFModulesPushforwardOf ⟨X, M⟩ f = ⟨Y, (AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj M⟩ := dite_eq_left rfl; delta JFModulesPushforwardOf at e; rw [e]; have e2 : JFModulesPushforwardOf ⟨Y, ((AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj M)⟩ g = ⟨Z, (AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom Y Z from g)).obj ((AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj M)⟩ := dite_eq_left rfl; delta JFModulesPushforwardOf at e2; have e3 : JFModulesPushforwardOf ⟨X, M⟩ (compOf g f) = ⟨Z, (AlgebraicGeometry.Scheme.Modules.pushforward (show AlgebraicGeometry.Scheme.Hom X Z from (compOf g f))).obj M⟩ := dite_eq_left rfl; delta JFModulesPushforwardOf at e3; rw [e2, e3]; exact ⟨rfl, ⟨((AlgebraicGeometry.Scheme.Modules.pushforwardComp _ _).app M).symm⟩⟩⟩
/- inversecomposite -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; simp_all, by
  unfold claim6; intro X Y Z f g M hM N hN Q hQ P hP h; obtain ⟨_, P⟩ := P; replace hP := hP.symm; subst hP; obtain ⟨rfl, rfl⟩ := h; have e : JFModulesPullbackOf ⟨Z, P⟩ g = ⟨Y, (AlgebraicGeometry.Scheme.Modules.pullback (show AlgebraicGeometry.Scheme.Hom Y Z from g)).obj P⟩ := dite_eq_left rfl; delta JFModulesPullbackOf at e; rw [e]; have e2 : JFModulesPullbackOf ⟨Y, ((AlgebraicGeometry.Scheme.Modules.pullback (show AlgebraicGeometry.Scheme.Hom Y Z from g)).obj P)⟩ f = ⟨X, (AlgebraicGeometry.Scheme.Modules.pullback (show AlgebraicGeometry.Scheme.Hom X Y from f)).obj ((AlgebraicGeometry.Scheme.Modules.pullback (show AlgebraicGeometry.Scheme.Hom Y Z from g)).obj P)⟩ := dite_eq_left rfl; delta JFModulesPullbackOf at e2; have e3 : JFModulesPullbackOf ⟨Z, P⟩ (compOf g f) = ⟨X, (AlgebraicGeometry.Scheme.Modules.pullback (show AlgebraicGeometry.Scheme.Hom X Z from (compOf g f))).obj P⟩ := dite_eq_left rfl; delta JFModulesPullbackOf at e3; rw [e2, e3]; exact ⟨rfl, ⟨((AlgebraicGeometry.Scheme.Modules.pullbackComp _ _).app P).symm⟩⟩⟩
/- restrictquasi -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; simp_all, by
  unfold claim7; intro Y X U hU M hM h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; have e : JFModulesRestrictOf ⟨X, M⟩ ⟨X, U⟩ = ⟨U.toScheme, AlgebraicGeometry.Scheme.Modules.restrict M U.ι⟩ := dite_eq_left rfl; delta JFModulesRestrictOf at e; rw [e]; have : SheafOfModules.IsQuasicoherent M := h; exact inferInstanceAs (SheafOfModules.IsQuasicoherent ((AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι).obj M))⟩
/- structurerestrict -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; simp_all, by
  unfold claim8; intro Y X U hU M hM N hN h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨rfl, rfl, rfl⟩ := h; have e : JFModulesRestrictOf ⟨X, (SheafOfModules.unit X.ringCatSheaf)⟩ ⟨X, U⟩ = ⟨U.toScheme, AlgebraicGeometry.Scheme.Modules.restrict (SheafOfModules.unit X.ringCatSheaf) U.ι⟩ := dite_eq_left rfl; delta JFModulesRestrictOf at e; rw [e]; exact ⟨rfl, ⟨AlgebraicGeometry.Scheme.Modules.restrictUnitIso _⟩⟩⟩
/- restrictinverse -/
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intro Z Y X U hU M hM N hN i; exact ⟨fun _ => hU.trans hM.symm, fun _ => hM⟩, by
  unfold claim9; intro Z Y X U hU M hM N hN i h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨_, M⟩ := M; replace hM := hM.symm; subst hM; obtain ⟨h, rfl⟩ := h; cases h; have e : JFModulesRestrictOf ⟨X, M⟩ ⟨X, U⟩ = ⟨U.toScheme, AlgebraicGeometry.Scheme.Modules.restrict M U.ι⟩ := dite_eq_left rfl; delta JFModulesRestrictOf at e; have e2 : JFModulesPullbackOf ⟨X, M⟩ U.ι = ⟨U.toScheme, (AlgebraicGeometry.Scheme.Modules.pullback (show AlgebraicGeometry.Scheme.Hom U.toScheme X from U.ι)).obj M⟩ := dite_eq_left rfl; delta JFModulesPullbackOf at e2; rw [e, e2]; exact ⟨rfl, ⟨(AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app M⟩⟩⟩

end GapSortJF58.Proofs
