import GapDeviceZ10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ10.Proofs
open GapDeviceZ10 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; apply ZZeroMem⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; obtain ⟨K, rfl⟩ := ‹ZIsAddSubmonoidOf _›; exact ⟨K, rfl, ⟨inferInstance⟩⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; apply ZOneMem⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; obtain ⟨J, hJ, h⟩ := h; exact ⟨J, hJ, h.toIsHausdorff⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; obtain ⟨J, hJ, h⟩ := h; exact ⟨J, hJ, h.toIsPrecomplete⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact zero_mem _⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i h; obtain ⟨J, hJ, h⟩ := h; exact ⟨J, hJ, h.isPrime⟩⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; exact ⟨_, rfl, ‹_›⟩⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; apply ZZeroMem⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; assumption⟩

end GapDeviceZ10.Proofs
