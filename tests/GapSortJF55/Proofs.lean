import GapSortJF55.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF55.Proofs
open GapSortJF55 Leanify.Types CategoryTheory AlgebraicGeometry

/- closedimmersion -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X I hI; exact inferInstanceAs (AlgebraicGeometry.IsClosedImmersion I.2.subschemeι)⟩
/- kernelinclusion -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro X I hI; exact inferInstanceAs (AlgebraicGeometry.QuasiCompact I.2.subschemeι), by
  unfold claim1; intro X I hI; exact congrArg (Sigma.mk I.1) (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι I.2)⟩
/- affineclosed -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X I hI h; obtain ⟨_, I⟩ := I; replace hI := hI.symm; subst hI; have : AlgebraicGeometry.IsAffine X := h; exact AlgebraicGeometry.isAffine_of_isAffineHom I.subschemeι⟩
/- inversemono -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; simp_all, by
  unfold claim3; intro X Y f I hI J hJ K hK h; obtain ⟨_, I⟩ := I; replace hI := hI.symm; subst hI; obtain ⟨_, J⟩ := J; replace hJ := hJ.symm; subst hJ; obtain ⟨⟨_, h⟩, rfl⟩ := h; have e : JFIdealSheafPullbackOf ⟨Y, I⟩ f = ⟨X, AlgebraicGeometry.Scheme.IdealSheafData.comap I (show AlgebraicGeometry.Scheme.Hom X Y from f)⟩ := dite_eq_left rfl; delta JFIdealSheafPullbackOf at e; have e2 : JFIdealSheafPullbackOf ⟨Y, J⟩ f = ⟨X, AlgebraicGeometry.Scheme.IdealSheafData.comap J (show AlgebraicGeometry.Scheme.Hom X Y from f)⟩ := dite_eq_left rfl; delta JFIdealSheafPullbackOf at e2; rw [e, e2]; exact ⟨rfl, (AlgebraicGeometry.Scheme.IdealSheafData.map_gc _).monotone_l h⟩⟩
/- kernelzero -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; simp_all, by
  unfold claim4; intro X Y f I hI J hJ K hK hf h; obtain ⟨_, K⟩ := K; replace hK := hK.symm; subst hK; subst h; have e : JFIdealSheafPullbackOf ⟨Y, (AlgebraicGeometry.Scheme.Hom.ker (show AlgebraicGeometry.Scheme.Hom X Y from f))⟩ f = ⟨X, AlgebraicGeometry.Scheme.IdealSheafData.comap (AlgebraicGeometry.Scheme.Hom.ker (show AlgebraicGeometry.Scheme.Hom X Y from f)) (show AlgebraicGeometry.Scheme.Hom X Y from f)⟩ := dite_eq_left rfl; delta JFIdealSheafPullbackOf at e; rw [e]; exact ⟨rfl, AlgebraicGeometry.Scheme.IdealSheafData.le_map_iff_comap_le.1 (AlgebraicGeometry.Scheme.Hom.le_ker_comp _ _)⟩⟩

end GapSortJF55.Proofs
