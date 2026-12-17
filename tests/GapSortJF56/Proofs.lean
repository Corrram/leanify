import GapSortJF56.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF56.Proofs
open GapSortJF56 Leanify.Types CategoryTheory AlgebraicGeometry

/- basicopensub -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X U hU V hV W hW s hs; obtain ⟨_, s⟩ := s; cases hs; exact ⟨rfl, AlgebraicGeometry.Scheme.basicOpen_le _ _⟩⟩
/- basicopenaffine -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X U hU V hV W hW s hs h; obtain ⟨_, s⟩ := s; cases hs; exact AlgebraicGeometry.IsAffineOpen.basicOpen h _⟩
/- sectionrestrict -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro X U hU V hV W hW s hs t ht h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨_, V⟩ := V; replace hV := hV.symm; subst hV; obtain ⟨_, s⟩ := s; cases hs; obtain ⟨_, h⟩ := h; exact ⟨V, rfl, h⟩, by
  unfold claim2; intro X U hU V hV W hW s hs t ht h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨_, V⟩ := V; replace hV := hV.symm; subst hV; obtain ⟨_, s⟩ := s; cases hs; obtain ⟨⟨_, h⟩, rfl, rfl⟩ := h; have hh : JFSectionRestrictDomOf ⟨⟨X, U⟩, s⟩ ⟨X, V⟩ := ⟨V, rfl, h⟩; have e : JFSectionRestrictOf ⟨⟨X, U⟩, s⟩ ⟨X, V⟩ = _ := dite_eq_left hh; delta JFSectionRestrictOf at e; rw [e]; exact ⟨rfl, (AlgebraicGeometry.Scheme.basicOpen_res _ _ _).le.trans inf_le_right⟩⟩
/- basicopenpullback -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; simp_all, by
  unfold claim3; intro X Y f U hU V hV s hs h; obtain ⟨⟨_, U⟩, s⟩ := s; cases hs; replace hU := hU.symm; subst hU; subst h; have e : JFOpenPreimageOf ⟨Y, (AlgebraicGeometry.Scheme.basicOpen Y s)⟩ f = ⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ (AlgebraicGeometry.Scheme.basicOpen Y s)⟩ := dite_eq_left rfl; delta JFOpenPreimageOf at e; have e3 : JFSectionPullbackOf ⟨⟨Y, U⟩, s⟩ f = _ := dite_eq_left rfl; delta JFSectionPullbackOf at e3; rw [e, e3]; refine (congrArg (fun k : X ⟶ Y => (⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from k) ⁻¹ᵁ (AlgebraicGeometry.Scheme.basicOpen Y s)⟩ : JFOpenSubschemeOf)) (CategoryTheory.Category.comp_id f).symm).trans ?_; exact congrArg (Sigma.mk X) (AlgebraicGeometry.Scheme.preimage_basicOpen _ _)⟩
/- restrictaffine -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; simp_all, by
  unfold claim4; intro X Y f U hU h; exact ⟨fun V hV => by
    have : AlgebraicGeometry.IsAffineHom (show AlgebraicGeometry.Scheme.Hom X Y from f) := h
    have h1 : AlgebraicGeometry.IsAffineOpen ((JFOpenAtOf U Y).ι ''ᵁ V) := hV.image_of_isOpenImmersion _
    have h2 := AlgebraicGeometry.IsAffineHom.isAffine_preimage (f := (show AlgebraicGeometry.Scheme.Hom X Y from f)) _ h1
    rw [← (AlgebraicGeometry.Scheme.Opens.ι _).isAffineOpen_iff_of_isOpenImmersion, AlgebraicGeometry.image_morphismRestrict_preimage]; exact h2⟩⟩
/- restrictopen -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; simp_all, by
  unfold claim5; intro X Y f U hU h; have : AlgebraicGeometry.IsOpenImmersion (show AlgebraicGeometry.Scheme.Hom X Y from f) := h; exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.morphismRestrict (show AlgebraicGeometry.Scheme.Hom X Y from f) (JFOpenAtOf U Y)))⟩
/- restrictfromto -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro X Y f U hU V hV W hW hf; refine ⟨hU, fun h => ⟨hU, ?_⟩⟩; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨_, V⟩ := V; replace hV := hV.symm; subst hV; obtain ⟨rfl, h⟩ := h; have e : JFOpenPreimageOf ⟨Y, U⟩ f = ⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ U⟩ := dite_eq_left rfl; delta JFOpenPreimageOf at e; rw [e] at h; obtain ⟨_, h⟩ := h; exact ⟨V, rfl, by rw [show JFOpenAtOf ⟨Y, U⟩ Y = U from dite_eq_left rfl]; exact h⟩, by
  unfold claim6; intro X Y f U hU V hV W hW hf h; have hf : AlgebraicGeometry.IsOpenImmersion (show AlgebraicGeometry.Scheme.Hom X Y from f) := hf; change AlgebraicGeometry.IsOpenImmersion (AlgebraicGeometry.Scheme.Hom.resLE (show AlgebraicGeometry.Scheme.Hom X Y from f) (JFOpenAtOf U Y) (JFOpenAtOf V X ⊓ (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ JFOpenAtOf U Y) inf_le_right); rw [AlgebraicGeometry.Scheme.Hom.resLE]; infer_instance⟩

end GapSortJF56.Proofs
