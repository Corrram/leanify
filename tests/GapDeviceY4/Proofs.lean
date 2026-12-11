import GapDeviceY4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceY4.Proofs
open GapDeviceY4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; exact ⟨CategoryTheory.asIso (CategoryTheory.Limits.pullback.fst _ _)⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; exact ⟨(CategoryTheory.asIso (CategoryTheory.Limits.pushout.inl _ _)).symm⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; exact CategoryTheory.Limits.isZero_kernel_of_mono _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; subst_vars; exact CategoryTheory.Limits.isZero_cokernel_of_epi _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; exact ⟨CategoryTheory.Limits.imageMonoIsoSource _⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; exact ⟨CategoryTheory.asIso (CategoryTheory.Limits.equalizer.ι _ _)⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; exact ⟨(CategoryTheory.asIso (CategoryTheory.Limits.coequalizer.π _ _)).symm⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; exact ⟨(CategoryTheory.asIso (CategoryTheory.Abelian.coimageImageComparison _)).symm⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; exact ⟨CategoryTheory.asIso (CategoryTheory.Abelian.coimageImageComparison _)⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; exact ⟨CategoryTheory.asIso (CategoryTheory.Limits.pullback.fst _ _)⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; infer_instance⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; infer_instance⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; infer_instance⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; infer_instance⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; infer_instance⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; infer_instance⟩

end GapDeviceY4.Proofs
