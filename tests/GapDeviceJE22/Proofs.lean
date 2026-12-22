import GapDeviceJE22.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE22.Proofs
open GapDeviceJE22 Leanify.Types CategoryTheory

theorem je_nat {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨⟨k, rfl⟩, h0⟩ := h
  exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩
theorem je_floor_succ {m n : ℝ} (h : n = m + 1) : ⌊m⌋ + 1 = ⌊n⌋ := by rw [h, Int.floor_add_one]
theorem je_int_add {x y : ℝ} (h : Leanify.Prelude.isInt x) (k : Leanify.Prelude.isInt y) : Leanify.Prelude.isInt (x + y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := k; exact ⟨a + b, by push_cast; ring⟩
theorem je_int_succ {x : ℝ} (h : Leanify.Prelude.isInt x) : Leanify.Prelude.isInt (x + 1) := je_int_add h ⟨1, by simp⟩
theorem je_int_pred {x : ℝ} (h : Leanify.Prelude.isInt x) : Leanify.Prelude.isInt (x - 1) := by
  obtain ⟨a, rfl⟩ := h; exact ⟨a - 1, by push_cast; ring⟩
theorem je_nat_succ {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat (x + 1) :=
  je_nat ⟨je_int_succ h.1, by linarith [h.2]⟩
macro "je_m" : tactic => `(tactic| (
  intros
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first
    | assumption
    | exact je_nat (by assumption)
    | exact je_nat (And.left (by assumption))
    | exact And.left (by assumption)
    | exact And.right (by assumption)
    | exact je_int_succ (by assumption)
    | exact je_int_pred (by assumption)
    | exact je_int_add (by assumption) (by assumption)
    | exact je_nat_succ (by assumption)
    | exact ⟨0, Nat.cast_zero⟩
    | exact ⟨1, Nat.cast_one⟩
    | (simp_all; done)
    | linarith
    | infer_instance))

/- constaug -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro n hn C _ A X _; rintro rfl; exact (inferInstance : IsIso (𝟙 A))⟩
/- constcoaug -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn C _ A _ X; rintro rfl; exact (inferInstance : IsIso (𝟙 A))⟩
/- augterm -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro C _ _ _ X _; exact ⟨Limits.terminalIsTerminal⟩⟩
/- auginit -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro C _ _ _ _ X; exact ⟨Limits.initialIsInitial⟩⟩
/- augobj -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro C _ X Y A B f hf; exact hf, by
  unfold claim4; intro C _ X Y A B f hf; rintro rfl; rw [dite_eq_left hf]; rfl⟩
/- augdrop -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro C _ X Y A B f hf; exact hf, by
  unfold claim5; intro C _ X Y A B f hf; rintro rfl; rw [dite_eq_left hf]; rfl⟩
/- augsource -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; intro C _ X Y A B f hf; simp only [Nat.floor_zero]; exact hf.1⟩
/- coaugobj -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro C _ X Y A B f hf; exact hf, by
  unfold claim7; intro C _ X Y A B f hf; rintro rfl; rw [dite_eq_left hf]; rfl⟩
/- coaugdrop -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro C _ X Y A B f hf; exact hf, by
  unfold claim8; intro C _ X Y A B f hf; rintro rfl; rw [dite_eq_left hf]; rfl⟩
/- augimage -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _ D _ F X _ A; rintro rfl; rfl⟩
/- coaugimage -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro C _ D _ F _ X A; rintro rfl; rfl⟩

end GapDeviceJE22.Proofs
