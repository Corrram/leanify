import GapDeviceY6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceY6.Proofs
open GapDeviceY6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ _ X hX; exact ⟨⟨hX.from_ _, hX.eq_of_src _ _, CategoryTheory.Limits.terminal.hom_ext _ _⟩⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ _ X hX; exact ⟨⟨hX.to_ _, CategoryTheory.Limits.initial.hom_ext _ _, hX.eq_of_tgt _ _⟩⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ _ X; exact CategoryTheory.mono_of_mono_fac (CategoryTheory.Limits.prod.lift_fst (CategoryTheory.CategoryStruct.id X) (CategoryTheory.CategoryStruct.id X))⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; exact ⟨⟨_, CategoryTheory.Groupoid.inv_comp _, CategoryTheory.Groupoid.comp_inv _⟩⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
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

end GapDeviceY6.Proofs
