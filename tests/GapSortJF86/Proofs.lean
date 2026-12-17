import GapSortJF86.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF86.Proofs
open GapSortJF86 Leanify.Types CategoryTheory AlgebraicGeometry

/- sectionsupport -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X U hU s hs I hI h; obtain ⟨h, h2⟩ := h; obtain ⟨⟨Z, V⟩, s⟩ := s
  have h : V = ⊤ := h; subst h; have e : JFSectionIdealOf ⟨⟨Z, ⊤⟩, s⟩ = _ := dite_eq_left rfl; delta JFSectionIdealOf at e; replace h2 := h2.trans e; subst h2
  refine congrArg (Sigma.mk Z) ?_; apply TopologicalSpace.Opens.ext
  show ((AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).support : Set Z)ᶜ = _
  rw [AlgebraicGeometry.Scheme.IdealSheafData.coe_support_ofIdealTop, AlgebraicGeometry.Scheme.zeroLocus_span, AlgebraicGeometry.Scheme.zeroLocus_singleton]; exact compl_compl _⟩
/- reducednilradical -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X
  have (i : X.affineOpens) : AlgebraicGeometry.IsReduced ((AlgebraicGeometry.Scheme.nilradical X).subschemeCover.openCover.X i) := by
    have : _root_.IsReduced (X.presheaf.obj (Opposite.op i.1) ⧸ (AlgebraicGeometry.Scheme.nilradical X).ideal i) := by
      rw [← Ideal.isRadical_iff_quotient_reduced]; exact Ideal.radical_isRadical _
    exact inferInstanceAs (AlgebraicGeometry.IsReduced (AlgebraicGeometry.Spec (CommRingCat.of (X.presheaf.obj (Opposite.op i.1) ⧸ (AlgebraicGeometry.Scheme.nilradical X).ideal i))))
  exact @AlgebraicGeometry.IsReduced.of_openCover _ (AlgebraicGeometry.Scheme.nilradical X).subschemeCover.openCover this⟩
/- zeronilradical -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X I hI h; obtain ⟨h, rfl⟩ := h; have : AlgebraicGeometry.IsReduced X := h; exact (AlgebraicGeometry.Scheme.isIso_subschemeι_iff_eq_bot _).2 AlgebraicGeometry.Scheme.nilradical_eq_bot⟩
/- mapssubscheme -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro X Y f I hI J hJ h; exact ⟨hI, h⟩, by
  unfold claim3; intro X Y f I hI J hJ h; obtain ⟨_, I⟩ := I; replace hI := hI.symm; subst hI; obtain ⟨_, J⟩ := J; replace hJ := hJ.symm; subst hJ; let g : AlgebraicGeometry.Scheme.Hom X Y := f; obtain ⟨h1, h2⟩ := h; replace h2 := eq_of_heq (Sigma.mk.inj (h2.trans (dite_eq_left rfl))).2; have h3 : J = I.map g := h2; exact ⟨rfl, rfl, AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap I J g h3.le, AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap_subschemeι I J g h3.le⟩⟩

end GapSortJF86.Proofs
