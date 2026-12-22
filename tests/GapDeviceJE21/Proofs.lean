import GapDeviceJE21.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE21.Proofs
open GapDeviceJE21 Leanify.Types CategoryTheory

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

theorem je_lt {i j : ℝ} (hi : Leanify.Prelude.isInt i ∧ 0 ≤ i) (hj : Leanify.Prelude.isInt j ∧ 0 ≤ j) (h : i < j) : ⌊i⌋₊ < ⌊j⌋₊ := by
  obtain ⟨a, rfl⟩ := je_nat hi; obtain ⟨b, rfl⟩ := je_nat hj
  simpa using h

/- faceiter -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro m hm n hn C _ X h; rw [dite_eq_left (Nat.floor_le_floor h)]; exact @IsSplitEpi.epi _ _ _ _ _ ⟨⟨⟨X.σ₀Iter _ (Nat.add_sub_of_le (Nat.floor_le_floor h)), X.σ₀Iter_δ₀Iter _ _⟩⟩⟩⟩
/- degiter -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro m hm n hn C _ X h; rw [dite_eq_left (Nat.floor_le_floor h)]; exact @IsSplitMono.mono _ _ _ _ _ ⟨⟨⟨X.δ₀Iter _ (Nat.add_sub_of_le (Nat.floor_le_floor h)), X.σ₀Iter_δ₀Iter _ _⟩⟩⟩⟩
/- cofaceiter -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro m hm n hn h; rw [dite_eq_left (Nat.floor_le_floor h)]; exact @IsSplitMono.mono _ _ _ _ _ ⟨⟨⟨SimplexCategory.σ₀Iter _ (Nat.add_sub_of_le (Nat.floor_le_floor h)), SimplexCategory.δ₀Iter_σ₀Iter _ _⟩⟩⟩⟩
/- codegiter -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro m hm n hn h; rw [dite_eq_left (Nat.floor_le_floor h)]; exact @IsSplitEpi.epi _ _ _ _ _ ⟨⟨⟨SimplexCategory.δ₀Iter _ (Nat.add_sub_of_le (Nat.floor_le_floor h)), SimplexCategory.δ₀Iter_σ₀Iter _ _⟩⟩⟩⟩
/- simplexedge -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro i hi j hj n hn h1 h; have h2 : ⌊i⌋₊ < ⌊j⌋₊ := je_lt hi hj h; have h3 := Nat.floor_le_floor h1
  have h4 : Fin.ofNat (⌊n⌋₊ + 1) ⌊i⌋₊ < Fin.ofNat (⌊n⌋₊ + 1) ⌊j⌋₊ := by rw [Fin.lt_def]; simp only [Fin.ofNat]; rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [dite_eq_left h4.le, SimplexCategory.mono_iff_injective]
  intro a b e; fin_cases a <;> fin_cases b
  · rfl
  · exact absurd e h4.ne
  · exact absurd e h4.ne'
  · rfl⟩
/- simplexinterval -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro i hi j hj n hn h1 h; have h2 := Nat.floor_le_floor h; have h3 := Nat.floor_le_floor h1
  rw [dite_eq_left (show ⌊i⌋₊ + (⌊j⌋₊ - ⌊i⌋₊) ≤ ⌊n⌋₊ by omega), SimplexCategory.mono_iff_injective]
  intro a b e; have := congrArg Fin.val e; ext; change a.1 + _ = b.1 + _ at this; omega⟩

end GapDeviceJE21.Proofs
