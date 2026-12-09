import GapDeviceZ6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ6.Proofs
open GapDeviceZ6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨K, L, h1, h2, h⟩ := h; exact ⟨L, K, h2, h1, h.symm⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact Nat.cast_nonneg _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; apply ZZeroMem⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact ⟨_, rfl, inferInstance⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; apply ZZeroMem⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; apply ZZeroMem⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; apply ZOneMem⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; apply ZOneMem⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; apply ZOneMem⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; apply ZOneMem⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; exact AddSubgroup.subset_normalClosure ‹_›⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; apply ZOneMem⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; apply ZOneMem⟩

end GapDeviceZ6.Proofs
