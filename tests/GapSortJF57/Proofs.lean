import GapSortJF57.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF57.Proofs
open GapSortJF57 Leanify.Types CategoryTheory AlgebraicGeometry

/- supportmono -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X I hI J hJ U hU h; obtain ⟨_, I⟩ := I; replace hI := hI.symm; subst hI; obtain ⟨_, J⟩ := J; replace hJ := hJ.symm; subst hJ; obtain ⟨⟨_, h⟩, rfl⟩ := h; exact ⟨rfl, fun x hx hx2 => hx (AlgebraicGeometry.Scheme.IdealSheafData.support_antitone h hx2)⟩⟩
/- radicalsupport -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X I hI J hJ h; subst h; rfl⟩
/- vanishingsupport -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X I hI J hJ U hU h; subst h; obtain ⟨_, U⟩ := U; replace hU := hU.symm; subst hU; refine congrArg (Sigma.mk X) ?_; ext x; simp⟩
/- vanishingreduced -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X I hI J hJ U hU h; subst h; refine @AlgebraicGeometry.IsReduced.of_openCover _ (AlgebraicGeometry.Scheme.AffineOpenCover.openCover (AlgebraicGeometry.Scheme.IdealSheafData.subschemeCover _)) fun V => ?_
  refine (AlgebraicGeometry.affine_isReduced_iff _).2 ?_; refine (Ideal.isRadical_iff_quotient_reduced _).1 ?_; exact PrimeSpectrum.isRadical_vanishingIdeal _⟩
/- directinverse -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro X Y f I hI K hK J hJ L hL hf; exact ⟨⟨hI, hf⟩, fun _ => hJ⟩, by
  unfold claim4; intro X Y f I hI K hK J hJ L hL hf h; have hf : AlgebraicGeometry.QuasiCompact (show AlgebraicGeometry.Scheme.Hom X Y from f) := hf; obtain ⟨_, I⟩ := I; replace hI := hI.symm; subst hI; obtain ⟨_, J⟩ := J; replace hJ := hJ.symm; subst hJ; obtain ⟨rfl, rfl⟩ := h; have e : JFIdealSheafPullbackOf ⟨Y, J⟩ f = ⟨X, AlgebraicGeometry.Scheme.IdealSheafData.comap J (show AlgebraicGeometry.Scheme.Hom X Y from f)⟩ := dite_eq_left rfl; delta JFIdealSheafPullbackOf at e; have e2 : JFIdealSheafPushOf ⟨X, I⟩ f = ⟨Y, AlgebraicGeometry.Scheme.IdealSheafData.map I (show AlgebraicGeometry.Scheme.Hom X Y from f)⟩ := dite_eq_left rfl; delta JFIdealSheafPushOf at e2; rw [e, e2]; exact ⟨fun ⟨_, h⟩ => ⟨rfl, AlgebraicGeometry.Scheme.IdealSheafData.le_map_iff_comap_le.1 h⟩, fun ⟨_, h⟩ => ⟨rfl, AlgebraicGeometry.Scheme.IdealSheafData.le_map_iff_comap_le.2 h⟩⟩⟩
/- smoothlocus -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro X Y f h; have hh : AlgebraicGeometry.Smooth (show AlgebraicGeometry.Scheme.Hom X Y from f) := h; infer_instance, by
  unfold claim5; intro X Y f h; have hh : AlgebraicGeometry.Smooth (show AlgebraicGeometry.Scheme.Hom X Y from f) := h; have h0 : AlgebraicGeometry.LocallyOfFinitePresentation (show AlgebraicGeometry.Scheme.Hom X Y from f) := inferInstance; have e : JFSmoothLocusOf f = ⟨X, ⊤⟩ := (dite_eq_left h0).trans (congrArg (Sigma.mk X) (AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top _)); delta JFSmoothLocusOf at e; rw [e]; exact (AlgebraicGeometry.Scheme.topIso X).isIso_hom⟩
/- quasifinitelocus -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro X Y f h; exact h.1, by
  unfold claim6; intro X Y f h; have hh : AlgebraicGeometry.LocallyQuasiFinite (show AlgebraicGeometry.Scheme.Hom X Y from f) := h.2; have h1 : AlgebraicGeometry.LocallyOfFiniteType (show AlgebraicGeometry.Scheme.Hom X Y from f) := h.1; have h0 : AlgebraicGeometry.LocallyOfFiniteType (show AlgebraicGeometry.Scheme.Hom X Y from f) := inferInstance; have e : JFQuasiFiniteLocusOf f = ⟨X, ⊤⟩ := (dite_eq_left h0).trans (congrArg (Sigma.mk X) (AlgebraicGeometry.Scheme.Hom.quasiFiniteLocus_eq_top _)); delta JFQuasiFiniteLocusOf at e; rw [e]; exact (AlgebraicGeometry.Scheme.topIso X).isIso_hom⟩

end GapSortJF57.Proofs
