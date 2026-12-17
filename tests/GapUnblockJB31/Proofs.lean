import GapUnblockJB31.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB31.Proofs
open GapUnblockJB31 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y f h x; have := h; exact AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.stalk_iso f x⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro J _ F j ⟨h⟩
  exact CategoryTheory.Limits.IsColimit.isIso_ι_app_of_isTerminal (AlgebraicGeometry.PresheafedSpace.colimitCoconeIsColimit F) j h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X U h; exact TopCat.Presheaf.isSheaf_of_isOpenEmbedding (TopologicalSpace.Opens.isOpenEmbedding U) h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X; exact X.IsSheaf⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro Y X _ f h e; subst e; have := h
  exact ⟨AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.toScheme Y f.toHom, (AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.locallyRingedSpace_toLocallyRingedSpace f).symm⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R; exact ⟨AlgebraicGeometry.Spec R, rfl⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X U ⟨U1, s⟩ h1 ⟨U2, t⟩ h2 H
  dsimp only at h1 h2; subst h1; subst h2
  congr 1
  refine TopCat.Presheaf.section_ext X.sheaf _ s t fun x hx => ?_
  obtain ⟨a, b, c⟩ := H x
  exact c⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X U ⟨U1, s⟩ h1
  dsimp only at h1; subst h1
  constructor
  · intro h; exact AlgebraicGeometry.RingedSpace.basicOpen_of_isUnit X.toRingedSpace h
  · intro h
    refine AlgebraicGeometry.RingedSpace.isUnit_of_isUnit_germ X.toRingedSpace _ s fun x hx => ?_
    have hx' : x ∈ X.toRingedSpace.basicOpen s := by rw [show X.toRingedSpace.basicOpen s = _ from h]; exact hx
    exact (AlgebraicGeometry.RingedSpace.mem_basicOpen _ s x hx).1 hx'⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X U ⟨U1, s⟩ h1 x ⟨n, h⟩
  dsimp only at h1; subst h1
  rw [AlgebraicGeometry.RingedSpace.mem_zeroLocus_iff]
  intro a ha hx
  have ha : a = s := ha
  rw [ha] at hx
  have hU := AlgebraicGeometry.RingedSpace.basicOpen_le X.toRingedSpace s hx
  have u := (AlgebraicGeometry.RingedSpace.mem_basicOpen _ s x hU).1 hx
  have z : (CategoryTheory.ConcreteCategory.hom (X.presheaf.germ U1 x hU)) s ^ n = 0 := by rw [← map_pow]; dsimp only at h; rw [h, map_zero]
  have : Nontrivial (X.presheaf.stalk x) := (X.isLocalRing x).toNontrivial
  exact not_isUnit_zero (z ▸ u.pow n)⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X U V ⟨U1, s⟩ h1 x h2
  dsimp only at h1; subst h1; subst h2
  rw [AlgebraicGeometry.RingedSpace.mem_zeroLocus_iff]
  refine ⟨fun h => h s rfl, fun h a ha => ?_⟩
  have ha : a = s := ha
  rw [ha]; exact h⟩

end GapUnblockJB31.Proofs
