import GapTensorMN1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTensorMN1.Proofs
open GapTensorMN1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; simp [TensorProduct.add_tmul]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; simp [TensorProduct.smul_tmul]⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; simp⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; simp⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; exact ⟨by assumption, by assumption⟩, by
  unfold claim7; intros; subst_vars; simp [*]⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; exact ⟨by assumption, by assumption⟩, by
  unfold claim8; intros; simp [*]⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intros; assumption, by
  unfold claim9; intros; subst_vars; simp [*]⟩

theorem proof10 : obligation10 := ⟨by unfold meaningful10; intros; assumption, by
  unfold claim10; intros; subst_vars; simp [*]⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; simp⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; simp⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; assumption⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; simp⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; subst_vars; simp [TensorProduct.add_tmul]⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; subst_vars; simp [TensorProduct.tmul_add]⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; simp [TensorProduct.add_tmul]⟩

end GapTensorMN1.Proofs
