import GapDeviceZ11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ11.Proofs
open GapDeviceZ11 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact ⟨_, rfl⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact ⟨_, rfl⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; apply ZZeroMem⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; apply ZOneMem⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; apply ZOneMem⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; exact (Matrix.mem_specialUnitaryGroup_iff.mp h).1⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rfl⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rfl⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i x hx; have h := (SimpleGraph.support_spanningCoe _).le hx; obtain ⟨y, -, rfl⟩ := h; exact y.2⟩

end GapDeviceZ11.Proofs
