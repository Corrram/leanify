import GapSortJF88.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF88.Proofs
open GapSortJF88 Leanify.Types CategoryTheory AlgebraicGeometry

/- sheafifysheaf -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ F P h; subst h
  have h (x : TopCat.of X) : CategoryTheory.IsIso ((TopCat.Presheaf.stalkFunctor Type x).map (TopCat.Presheaf.toSheafify F.1)) := by
    have e : (TopCat.Presheaf.stalkFunctor Type x).map (TopCat.Presheaf.toSheafify F.1) ≫ TopCat.Presheaf.stalkToFiber F.1 x = 𝟙 _ := by
      apply TopCat.Presheaf.stalk_hom_ext
      intro U hx
      ext s
      have h1 : (TopCat.Presheaf.stalkFunctor Type x).map (TopCat.Presheaf.toSheafify F.1) (TopCat.Presheaf.germ F.1 U x hx s) = TopCat.Presheaf.germ (TopCat.Presheaf.sheafify F.1).1 U x hx ((TopCat.Presheaf.toSheafify F.1).app (Opposite.op U) s) := TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _
      show TopCat.Presheaf.stalkToFiber F.1 x ((TopCat.Presheaf.stalkFunctor Type x).map (TopCat.Presheaf.toSheafify F.1) (TopCat.Presheaf.germ F.1 U x hx s)) = TopCat.Presheaf.germ F.1 U x hx s
      rw [h1]
      exact TopCat.stalkToFiber_germ _ _ _ _ _
    have e' (y) : TopCat.Presheaf.stalkToFiber F.1 x ((TopCat.Presheaf.stalkFunctor Type x).map (TopCat.Presheaf.toSheafify F.1) y) = y := CategoryTheory.ConcreteCategory.congr_hom e y
    exact (CategoryTheory.isIso_iff_bijective _).2 ⟨Function.LeftInverse.injective e', fun y => ⟨TopCat.Presheaf.stalkToFiber F.1 x y, TopCat.Presheaf.stalkToFiber_injective F.1 x (e' _)⟩⟩
  let f : F ⟶ TopCat.Presheaf.sheafify F.1 := ⟨TopCat.Presheaf.toSheafify F.1⟩
  have := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f
  exact ⟨(CategoryTheory.asIso f).symm⟩⟩
/- flasqueextends -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro X _ F U hU V hV s hs h t ht; have h1 := h.2; have h2 := ht.2; exact ⟨hU, fun x hx => h2.symm ▸ h1 x hx⟩, by
  unfold claim1; intro X _ F U hU V hV s hs h; obtain ⟨⟨_, U1⟩, s⟩ := s; obtain ⟨hs1, hs2⟩ := hs; have hs1 : F = _ := hs1.symm; subst hs1; obtain ⟨h1, h2⟩ := h
  have h3 : U1 ≤ (⟨V, hV⟩ : TopologicalSpace.Opens (TopCat.of X)) := fun x hx => h2 x (hs2 ▸ hx)
  have h1 := TopCat.Presheaf.IsFlasque.epi (self := h1) (CategoryTheory.homOfLE h3).op; obtain ⟨t, ht⟩ := (CategoryTheory.epi_iff_surjective _).1 h1 s
  have hs2 : (U1 : Set X) = U := hs2; subst hs2
  refine ⟨⟨(F, ⟨V, hV⟩), t⟩, ⟨rfl, rfl⟩, ?_⟩; have e : JFTopRestrictOf ⟨(F, ⟨V, hV⟩), t⟩ (U1 : Set X) = _ := dite_eq_left ⟨hU, h2⟩
  exact (e.trans (congrArg (Sigma.mk (F, U1)) ht)).symm⟩
/- restricttwice -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro X _ F U hU V hV W hW s hs t ht a ha h1 h2; exact ⟨⟨⟨hV, fun x hx => hs.2.symm ▸ h2 x hx⟩, fun _ => ⟨hW, fun x hx => ht.2.symm ▸ h1 x hx⟩⟩, fun _ => ⟨hW, fun x hx => hs.2.symm ▸ h2 x (h1 x hx)⟩⟩, by
  unfold claim2; intro X _ F U hU V hV W hW s hs t ht a ha h1 h2 h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨⟨_, U1⟩, s⟩ := s; obtain ⟨hs1, hs2⟩ := hs; have hs1 : F = _ := hs1.symm; subst hs1; have hs2 : (U1 : Set X) = U := hs2; subst hs2
  have e1 : JFTopRestrictOf ⟨(F, U1), s⟩ V = _ := dite_eq_left ⟨hV, h2⟩; delta JFTopRestrictOf at e1; have e2 : JFTopRestrictOf ⟨(F, U1), s⟩ W = _ := dite_eq_left ⟨hW, fun x hx => h2 x (h1 x hx)⟩
  have e3 : JFTopRestrictOf ⟨(F, ⟨V, hV⟩), F.1.map (CategoryTheory.homOfLE (show (⟨V, hV⟩ : TopologicalSpace.Opens X) ≤ U1 from h2)).op s⟩ W = _ := dite_eq_left ⟨hW, h1⟩
  refine ((congrArg (fun z => JFTopRestrictOf z W) e1).trans e3).trans (Eq.trans ?_ e2.symm)
  refine congrArg (Sigma.mk _) ?_; delta JFTopRestrictOf at e2; show F.1.map _ (F.1.map _ s) = F.1.map _ s; rw [← CategoryTheory.ConcreteCategory.comp_apply, ← F.1.map_comp]; rfl⟩
/- locality -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro X _ F U hU V hV W hW s hs t ht a ha b hb; have i1 : U ⊆ W := fun x hx => (hW.2 x).2 (Or.inl hx); have i2 : V ⊆ W := fun x hx => (hW.2 x).2 (Or.inr hx); exact ⟨⟨hU, fun x hx => hs.2.symm ▸ i1 hx⟩, fun _ => ⟨⟨hU, fun x hx => ht.2.symm ▸ i1 hx⟩, fun _ => ⟨⟨hV, fun x hx => hs.2.symm ▸ i2 hx⟩, fun _ => ⟨hV, fun x hx => ht.2.symm ▸ i2 hx⟩⟩⟩⟩, by
  unfold claim3; intro X _ F U hU V hV W hW s hs t ht a ha b hb h; have i1 : U ⊆ W := fun x hx => (hW.2 x).2 (Or.inl hx); have i2 : V ⊆ W := fun x hx => (hW.2 x).2 (Or.inr hx); obtain ⟨h1, h2, h3, h4⟩ := h; replace h1 := h1.symm.trans h2; replace h3 := h3.symm.trans h4; obtain ⟨⟨_, W1⟩, s⟩ := s; obtain ⟨hs1, hs2⟩ := hs; have hs1 : F = _ := hs1.symm; subst hs1; obtain ⟨⟨_, W2⟩, t⟩ := t; obtain ⟨ht1, ht2⟩ := ht; have ht1 : F = _ := ht1.symm; subst ht1; have ht2 : W2 = W1 := TopologicalSpace.Opens.ext (ht2.trans hs2.symm); subst ht2; have hs2 : (W2 : Set X) = W := hs2; subst hs2
  have e1 : JFTopRestrictOf ⟨(F, W2), s⟩ U = _ := dite_eq_left ⟨hU, i1⟩; delta JFTopRestrictOf at e1; have e2 : JFTopRestrictOf ⟨(F, W2), t⟩ U = _ := dite_eq_left ⟨hU, i1⟩
  have e3 : JFTopRestrictOf ⟨(F, W2), s⟩ V = _ := dite_eq_left ⟨hV, i2⟩; delta JFTopRestrictOf at e2; have e4 : JFTopRestrictOf ⟨(F, W2), t⟩ V = _ := dite_eq_left ⟨hV, i2⟩
  replace h1 := eq_of_heq (Sigma.mk.inj (e1.symm.trans (h1.trans e2))).2; delta JFTopRestrictOf at e4; replace h3 := eq_of_heq (Sigma.mk.inj (e3.symm.trans (h3.trans e4))).2
  exact congrArg (Sigma.mk (F, W2)) (TopCat.Sheaf.eq_of_locally_eq₂ F (U₁ := ⟨U, hU⟩) (U₂ := ⟨V, hV⟩) (CategoryTheory.homOfLE i1) (CategoryTheory.homOfLE i2) (fun x hx => (hW.2 x).1 hx) s t h1 h3)⟩

end GapSortJF88.Proofs
