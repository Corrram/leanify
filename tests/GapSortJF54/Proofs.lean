import GapSortJF54.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF54.Proofs
open GapSortJF54 Leanify.Types CategoryTheory AlgebraicGeometry

/- affineopen -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro A Y X U hU; exact ⟨hU, Iff.rfl⟩⟩
/- affinecompact -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro A Y X U hU h; exact AlgebraicGeometry.IsAffineOpen.isCompact h⟩
/- inclusionopen -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro A Y X U hU; exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion U.2.ι)⟩
/- tospeciso -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro A Y X U hU; refine ⟨hU, fun h => ?_, fun h => ?_⟩
  · have : AlgebraicGeometry.IsAffine U.2.toScheme := h
    change CategoryTheory.IsIso U.2.toSpecΓ
    rw [AlgebraicGeometry.Scheme.Opens.toSpecΓ]; infer_instance
  · have : CategoryTheory.IsIso U.2.toSpecΓ := h
    exact AlgebraicGeometry.IsAffine.of_isIso U.2.toSpecΓ⟩
/- sections -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro A Y X U hU h; obtain ⟨h, rfl, rfl⟩ := h; exact ⟨AlgebraicGeometry.IsAffineOpen.isoSpec h⟩⟩
/- preimagemono -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; simp_all, by
  unfold claim5; intro X Y f U hU V hV W hW h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨_, V⟩ := V; replace hV := hV.symm; subst hV; obtain ⟨⟨_, h⟩, rfl⟩ := h; have e : JFOpenPreimageOf ⟨Y, U⟩ f = ⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ U⟩ := dite_eq_left rfl; delta JFOpenPreimageOf at e; have e2 : JFOpenPreimageOf ⟨Y, V⟩ f = ⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ V⟩ := dite_eq_left rfl; delta JFOpenPreimageOf at e2; rw [e, e2]; exact ⟨rfl, fun x hx => h hx⟩⟩
/- preimageaffine -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; simp_all, by
  unfold claim6; intro X Y f U hU h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨h, h2⟩ := h; have e : JFOpenPreimageOf ⟨Y, U⟩ f = ⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ U⟩ := dite_eq_left rfl; delta JFOpenPreimageOf at e; rw [e]; have : AlgebraicGeometry.IsAffineHom (show AlgebraicGeometry.Scheme.Hom X Y from f) := h; exact AlgebraicGeometry.IsAffineOpen.preimage h2 _⟩
/- preimagecompact -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; simp_all, by
  unfold claim7; intro X Y f U hU h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; obtain ⟨h, h2⟩ := h; have e : JFOpenPreimageOf ⟨Y, U⟩ f = ⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ U⟩ := dite_eq_left rfl; delta JFOpenPreimageOf at e; rw [e]; have : AlgebraicGeometry.QuasiCompact (show AlgebraicGeometry.Scheme.Hom X Y from f) := h; exact AlgebraicGeometry.Scheme.Hom.isCompact_preimage _ h2⟩
/- imagepreimage -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro X Y f U hU V hV hf; exact ⟨⟨hU, hf⟩, fun h => hV⟩, by
  unfold claim8; intro X Y f U hU V hV hf h; have hf : AlgebraicGeometry.IsOpenImmersion (show AlgebraicGeometry.Scheme.Hom X Y from f) := hf; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; have e1 : JFOpenImageOf ⟨X, U⟩ f = ⟨Y, (show AlgebraicGeometry.Scheme.Hom X Y from f) ''ᵁ U⟩ := dite_eq_left (⟨rfl, hf⟩ : X = X ∧ AlgebraicGeometry.IsOpenImmersion (show AlgebraicGeometry.Scheme.Hom X Y from f)); delta JFOpenImageOf at e1; rw [e1] at h; subst h; have e : JFOpenPreimageOf ⟨Y, ((show AlgebraicGeometry.Scheme.Hom X Y from f) ''ᵁ U)⟩ f = ⟨X, (show AlgebraicGeometry.Scheme.Hom X Y from f) ⁻¹ᵁ ((show AlgebraicGeometry.Scheme.Hom X Y from f) ''ᵁ U)⟩ := dite_eq_left rfl; delta JFOpenPreimageOf at e; rw [e]; exact congrArg (Sigma.mk X) (AlgebraicGeometry.Scheme.Hom.preimage_image_eq _ U)⟩
/- imageaffine -/
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intro X Y f U hU hf h; exact ⟨hU, hf⟩, by
  unfold claim9; intro X Y f U hU hf h; have hf : AlgebraicGeometry.IsOpenImmersion (show AlgebraicGeometry.Scheme.Hom X Y from f) := hf; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; have e1 : JFOpenImageOf ⟨X, U⟩ f = ⟨Y, (show AlgebraicGeometry.Scheme.Hom X Y from f) ''ᵁ U⟩ := dite_eq_left (⟨rfl, hf⟩ : X = X ∧ AlgebraicGeometry.IsOpenImmersion (show AlgebraicGeometry.Scheme.Hom X Y from f)); delta JFOpenImageOf at e1; rw [e1]; exact AlgebraicGeometry.IsAffineOpen.image_of_isOpenImmersion h _⟩

end GapSortJF54.Proofs
