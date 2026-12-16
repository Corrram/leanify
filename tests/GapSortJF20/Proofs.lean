import GapSortJF20.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF20.Proofs
open GapSortJF20 Leanify.Types CategoryTheory

/- zariskietale -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro J K h; obtain ⟨rfl, rfl⟩ := h; exact AlgebraicGeometry.Scheme.zariskiTopology_le_etaleTopology⟩
/- etalefppf -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro J K h; obtain ⟨rfl, rfl⟩ := h; exact CategoryTheory.Precoverage.toGrothendieck_mono (AlgebraicGeometry.Scheme.precoverage_mono fun _ _ _ _ => ⟨inferInstance, inferInstance⟩)⟩
/- etaleproetale -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro J K h; obtain ⟨rfl, rfl⟩ := h; exact AlgebraicGeometry.Scheme.etaleTopology_le_proetaleTopology⟩
/- proetalefpqc -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro J K h; obtain ⟨rfl, rfl⟩ := h; exact AlgebraicGeometry.Scheme.proetaleTopology_le_fpqcTopology⟩
/- fppffpqc -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro J K h; obtain ⟨rfl, rfl⟩ := h; exact AlgebraicGeometry.Scheme.fppfTopology_le_fpqcTopology⟩
/- etalesurjective -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro J K h; obtain ⟨rfl, rfl⟩ := h
  have e : AlgebraicGeometry.Scheme.jointlySurjectiveTopology.{0} = AlgebraicGeometry.Scheme.jointlySurjectivePrecoverage.{0}.toGrothendieck :=
    AlgebraicGeometry.Scheme.jointlySurjectiveTopology_eq_toGrothendieck_jointlySurjectivePretopology.trans CategoryTheory.Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck
  exact (CategoryTheory.Precoverage.toGrothendieck_mono inf_le_left).trans e.ge⟩
/- etalesub -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro J h; subst h; exact CategoryTheory.GrothendieckTopology.Subcanonical.of_le (AlgebraicGeometry.Scheme.etaleTopology_le_proetaleTopology.trans AlgebraicGeometry.Scheme.proetaleTopology_le_fpqcTopology)⟩
/- fppfsub -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro J h; subst h; exact (inferInstance : (AlgebraicGeometry.Scheme.fppfTopology).Subcanonical)⟩
/- proetalesub -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro J h; subst h; exact (inferInstance : (AlgebraicGeometry.Scheme.proetaleTopology).Subcanonical)⟩
/- fpqcsub -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro J h; subst h; exact (inferInstance : (AlgebraicGeometry.Scheme.fpqcTopology).Subcanonical)⟩

end GapSortJF20.Proofs
