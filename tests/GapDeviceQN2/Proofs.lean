import GapDeviceQN2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceQN2.Proofs
open GapDeviceQN2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain rfl := Set.ext h; exact MeasureTheory.Measure.isClosed_support⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; split <;> infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; split <;> infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; simp [Multiset.length_sort]⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; simp [Multiset.length_toList]⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; apply List.Shortlex.of_length_lt; assumption_mod_cast⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; assumption⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i h; obtain ⟨⟨k, rfl⟩, h0⟩ := h; have hk : (0:ℤ) ≤ k := (by exact_mod_cast h0); lift k to ℕ using hk; simp [PiNat.res_length]⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; subst_vars; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.multinomial_pos (s := _) (f := _)).ne'⟩

end GapDeviceQN2.Proofs
