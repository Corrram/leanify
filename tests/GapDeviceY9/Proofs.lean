import GapDeviceY9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceY9.Proofs
open GapDeviceY9 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; simp only [h.map_eq]; exact MeasureTheory.Measure.AbsolutelyContinuous.refl _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; exact MeasureTheory.measureReal_nonneg⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact MeasureTheory.tilted_absolutelyContinuous _ _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact MeasureTheory.Measure.absolutelyContinuous_of_le (MeasureTheory.Measure.singularPart_le _ _)⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact ProbabilityTheory.cond_absolutelyContinuous⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ μ A B hB x hx; exact (hB x).2 (MeasureTheory.subset_toMeasurable μ A hx)⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; assumption⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rfl⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; subst_vars; exact ProbabilityTheory.covariance_comm _ _⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; subst_vars; exact ProbabilityTheory.mgf_nonneg⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rfl⟩

end GapDeviceY9.Proofs
