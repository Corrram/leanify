import GapCatOZ8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatOZ8.Proofs
open GapCatOZ8 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; casesm* _ ∧ _; assumption, by
  unfold claim0; intros; casesm* _ ∧ _; exact CategoryTheory.epi_of_epi_fac (CategoryTheory.Limits.coequalizer.π_desc _ _)⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; casesm* _ ∧ _; assumption, by
  unfold claim1; intros; casesm* _ ∧ _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.equalizer.lift_ι _ _)⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; casesm* _ ∧ _; assumption, by
  unfold claim2; intros; casesm* _ ∧ _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.kernel.lift_ι _ _ _)⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; casesm* _ ∧ _; assumption, by
  unfold claim3; intros; casesm* _ ∧ _; exact (CategoryTheory.Limits.kernel.mapIso _ _ (CategoryTheory.asIso _) (CategoryTheory.asIso _) (by assumption)).isIso_hom⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; casesm* _ ∧ _; assumption, by
  unfold claim4; intros; casesm* _ ∧ _; exact CategoryTheory.epi_of_epi_fac (CategoryTheory.Limits.cokernel.π_desc _ _ _)⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; casesm* _ ∧ _; assumption, by
  unfold claim5; intros; casesm* _ ∧ _; exact (CategoryTheory.Limits.cokernel.mapIso _ _ (CategoryTheory.asIso _) (CategoryTheory.asIso _) (by assumption)).isIso_hom⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; casesm* _ ∧ _; exact ⟨‹_›, ‹_›⟩, by
  unfold claim6; intros; casesm* _ ∧ _; infer_instance⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; casesm* _ ∧ _; exact ⟨‹_›, ‹_›⟩, by
  unfold claim7; intros; casesm* _ ∧ _; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; constructor; intro Z a b h; apply CategoryTheory.Limits.pullback.hom_ext <;> [have h1 := congrArg (CategoryTheory.CategoryStruct.comp · (CategoryTheory.Limits.pullback.fst _ _)) h; have h1 := congrArg (CategoryTheory.CategoryStruct.comp · (CategoryTheory.Limits.pullback.snd _ _)) h] <;> simp only [CategoryTheory.Category.assoc, CategoryTheory.Limits.pullback.lift_fst, CategoryTheory.Limits.pullback.lift_snd, CategoryTheory.Category.comp_id] at h1 <;> exact h1⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; constructor; intro Z a b h; apply CategoryTheory.Limits.pushout.hom_ext <;> [have h1 := congrArg (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pushout.inl _ _) ·) h; have h1 := congrArg (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.pushout.inr _ _) ·) h] <;> simp only [← CategoryTheory.Category.assoc, CategoryTheory.Limits.pushout.inl_desc, CategoryTheory.Limits.pushout.inr_desc, CategoryTheory.Category.id_comp] at h1 <;> exact h1⟩

theorem proof10 : obligation10 := ⟨by unfold meaningful10; intros; casesm* _ ∧ _; exact ⟨‹_›, ‹_›⟩, by
  unfold claim10; intros; casesm* _ ∧ _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.IsPullback.lift_fst _ _ _ _)⟩
theorem proof11 : obligation11 := ⟨by unfold meaningful11; intros; casesm* _ ∧ _; exact ⟨‹_›, ‹_›⟩, by
  unfold claim11; intros; casesm* _ ∧ _; exact CategoryTheory.epi_of_epi_fac (CategoryTheory.IsPushout.inl_desc _ _ _ _)⟩

theorem proof12 : obligation12 := ⟨by unfold meaningful12; intros; casesm* _ ∧ _; exact ⟨‹_›, ‹_›⟩, by
  unfold claim12; intros; casesm* _ ∧ _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.IsKernelPair.lift_fst _ _ _ _)⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intros; casesm* _ ∧ _; assumption, by
  unfold claim13; intros; casesm* _ ∧ _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.image.map_homMk'_ι _)⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; infer_instance⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intros; casesm* _ ∧ _; exact ⟨‹_›, ‹_›⟩, by
  unfold claim15; intros; casesm* _ ∧ _; infer_instance⟩

theorem proof16 : obligation16 := ⟨by unfold meaningful16; intros; casesm* _ ∧ _; assumption, by
  unfold claim16; intros; casesm* _ ∧ _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.weakEqualizer.lift_ι _ _)⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intros; casesm* _ ∧ _; assumption, by
  unfold claim17; intros; casesm* _ ∧ _; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.weakPullback.lift_fst _ _ _)⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; rfl⟩
theorem proof19 : obligation19 := ⟨by unfold meaningful19; intros; exact ⟨‹_›, ‹_›⟩, by
  unfold claim19; intros; rfl⟩

end GapCatOZ8.Proofs
