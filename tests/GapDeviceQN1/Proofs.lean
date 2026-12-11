import GapDeviceQN1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQN1.Proofs
open GapDeviceQN1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact ErgodicSMul.toSMulInvariantMeasure (self := h)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact ErgodicVAdd.toVAddInvariantMeasure (self := h)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact ⟨⟨_, h⟩⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; exact ⟨⟨_, h⟩⟩⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; have := ‹Leanify.Types.YIsZeroOrProbabilityMeasureOf _›; infer_instance, by
  unfold claim7; intros; rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; have := h; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intros; have := ‹Leanify.Types.YIsZeroOrProbabilityMeasureOf _›; refine ⟨⟨0, by simp⟩, ?_⟩; simp only [Nat.floor_zero, pow_zero]; exact MeasureTheory.integrable_const _, by
  unfold claim13; intros; subst_vars; simp [ProbabilityTheory.moment]; try positivity⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; assumption⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; positivity⟩

end GapDeviceQN1.Proofs
