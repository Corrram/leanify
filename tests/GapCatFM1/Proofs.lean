import GapCatFM1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatFM1.Proofs
open GapCatFM1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ X I j Y f _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.Pi.lift_comp_π f j)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ X I j Y f _; exact CategoryTheory.epi_of_epi_fac (CategoryTheory.Limits.Sigma.ι_comp_desc f j)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ _ X I _ j Y f _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.biproduct.lift_π f j)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ _ _ X I _ j Y f _; exact CategoryTheory.epi_of_epi_fac (CategoryTheory.Limits.biproduct.ι_desc f j)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ _ _ I _ X Y f h; exact (CategoryTheory.Limits.biproduct.mapIso fun i => @CategoryTheory.asIso _ _ _ _ (f i) (h i)).isIso_hom⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact CategoryTheory.Category.id_comp _⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; exact CategoryTheory.Category.id_comp _⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; infer_instance⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; infer_instance⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; infer_instance⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intros; casesm* _ ∧ _; solve_by_elim, by
  unfold claim15; intros; casesm* _ ∧ _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.WidePullback.lift_base _ _ _ _)⟩

theorem proof16 : obligation16 := ⟨by unfold meaningful16; intros; casesm* _ ∧ _; solve_by_elim, by
  unfold claim16; intros; casesm* _ ∧ _; exact CategoryTheory.epi_of_epi_fac (CategoryTheory.Limits.WidePushout.head_desc _ _ _ _)⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; casesm* _ ∧ _; exact CategoryTheory.EffectiveEpiFamily.hom_ext _ _ _ _ (by assumption)⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; infer_instance⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intros; infer_instance⟩

end GapCatFM1.Proofs
