import GapDeviceQB3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQB3.Proofs
open GapDeviceQB3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact LieSubmodule.zero_mem _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; exact ⟨‹_›, ‹_›⟩, by
  unfold claim3; intros; rfl⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; rename_i h; exact ⟨isUnitIn_univ.mp h, isUnitIn_univ.mp h⟩, by
  unfold claim4; intros; rfl⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; rename_i h; exact ⟨isUnitIn_univ.mp h, isUnitIn_univ.mp h⟩, by
  unfold claim5; intros; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; simp [bernoulliPowerSeries]⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; simp [bernoulli'PowerSeries]⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; exact Subgroup.one_mem _⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

theorem proof12 : obligation12 := ⟨by unfold meaningful12; intros; exact ⟨‹_›, ‹_›⟩, by
  unfold claim12; intros; rfl⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact Filter.univ_mem⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intros; exact ⟨1, pow_one _⟩, by
  unfold claim15; intros; split <;> simp⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; exact Submodule.zero_mem _⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; assumption⟩

end GapDeviceQB3.Proofs
