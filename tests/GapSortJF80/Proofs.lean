import GapSortJF80.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF80.Proofs
open GapSortJF80 Leanify.Types CategoryTheory AlgebraicGeometry

/- birationalsymmetric -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y h; exact AlgebraicGeometry.Scheme.Birational.symm h⟩
/- birationaltransitive -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X Y Z h; exact AlgebraicGeometry.Scheme.Birational.trans h.1 h.2⟩
/- densebirational -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X U hU h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; exact AlgebraicGeometry.Scheme.Opens.birational_of_dense U h⟩
/- oversymmetric -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y Z f g h; obtain ⟨_, h⟩ := h; exact ⟨rfl, AlgebraicGeometry.Scheme.BirationalOver.symm h⟩⟩
/- overbirational -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X Y Z f g h; obtain ⟨_, h⟩ := h; obtain ⟨h, _⟩ := h; exact ⟨h⟩⟩
/- rationalinvariant -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X Y Z f g h; obtain ⟨⟨_, h⟩, h2⟩ := h; have : AlgebraicGeometry.Scheme.IsRationalOver (show AlgebraicGeometry.Scheme.Hom X Z from f) := h2; exact AlgebraicGeometry.Scheme.BirationalOver.isRationalOver _ _ (AlgebraicGeometry.Scheme.BirationalOver.symm h)⟩
/- isorational -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X Y f h; let g : AlgebraicGeometry.Scheme.Hom X Y := f; have h : @CategoryTheory.IsIso AlgebraicGeometry.Scheme _ X Y g := h; exact AlgebraicGeometry.Scheme.BirationalOver.isRationalOver _ (AlgebraicGeometry.AffineSpace Empty Y ↘ Y) (AlgebraicGeometry.Scheme.Hom.birationalOver (g ≫ CategoryTheory.inv (AlgebraicGeometry.AffineSpace Empty Y ↘ Y)) _ _ (by simp; rfl))⟩

end GapSortJF80.Proofs
