import GapDeviceY5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceY5.Proofs
open GapDeviceY5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨_, _⟩ := h; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; obtain ⟨_, _⟩ := h; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.biprod.lift_fst _ _)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact CategoryTheory.epi_of_epi_fac (CategoryTheory.Limits.biprod.inl_desc _ _)⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; obtain ⟨_, _⟩ := h; infer_instance⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; infer_instance⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; obtain ⟨_, _⟩ := h; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.CartesianMonoidalCategory.lift_fst _ _)⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro C _ _ _ X Y; exact CategoryTheory.epi_of_epi_fac (CategoryTheory.Limits.prod.lift_fst (CategoryTheory.CategoryStruct.id X) (0 : X ⟶ Y))⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro C _ _ _ X Y; exact CategoryTheory.epi_of_epi_fac (CategoryTheory.Limits.prod.lift_snd (0 : Y ⟶ X) (CategoryTheory.CategoryStruct.id Y))⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro C _ _ _ X Y; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.coprod.inl_desc (CategoryTheory.CategoryStruct.id X) (0 : Y ⟶ X))⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro C _ _ _ X Y; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.coprod.inr_desc (0 : X ⟶ Y) (CategoryTheory.CategoryStruct.id Y))⟩

end GapDeviceY5.Proofs
