import GapDeviceQN4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQN4.Proofs
open GapDeviceQN4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; apply ZOneMem⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact ⟨_, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact ⟨_, rfl⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact ⟨_, rfl⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact ⟨_, rfl⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; exact ⟨_, rfl⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i a; exact Subsemiring.mem_sumSq.mpr (IsSumSq.mul_self a)⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i a b; exact (IsSumSq.mul_self a).add (IsSumSq.mul_self b)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact IsSumNonzeroSq.sq ‹_›⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; apply ZOneMem⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; apply ZOneMem⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; apply ZOneMem⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; apply ZZeroMem⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; apply ZZeroMem⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; exact ⟨_, rfl⟩⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; apply ZOneMem⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; apply ZZeroMem⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; apply ZOneMem⟩

end GapDeviceQN4.Proofs
