import BracketPowers.Article

/-! # Proofs of the claims of `article.tex`

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace BracketPowers.Proofs
open BracketPowers Leanify.Types

/- rings and numbers -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ x y
  ring⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ x y
  ring⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ x y
  ring⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro x y
  ring⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro x y
  ring⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro x y
  ring⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro x y
  ring⟩

/- roots -/
theorem proof7 : obligation7 := by
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · have hy1 : (0 : ℝ) ≤ y + 1 := by
      have : (0 : ℝ) ≤ y := hy
      linarith
    have h2 : ¬ (2 : ℝ) = 0 := two_ne_zero
    exact ⟨⟨mul_nonneg hx hy1, h2⟩, ⟨hx, h2⟩, hy1, h2⟩
  · have hy1 : (0 : ℝ) ≤ y + 1 := by
      have : (0 : ℝ) ≤ y := hy
      linarith
    exact Real.mul_rpow hx hy1

/- factorials -/
theorem natural {n : ℝ} (h : Leanify.Prelude.isInt n ∧ 0 < n) : ∃ k : ℕ, n = (k : ℝ) + 1 := by
  obtain ⟨⟨z, rfl⟩, hz⟩ := h
  have hz : 0 < z := by exact_mod_cast hz
  obtain ⟨k, rfl⟩ := Int.eq_succ_of_zero_lt hz
  exact ⟨k, by push_cast; ring⟩

theorem proof8 : obligation8 := by
  refine ⟨?_, ?_⟩
  · unfold meaningful8; intro n h
    obtain ⟨k, rfl⟩ := natural h
    exact ⟨⟨k + 2, by push_cast; ring⟩, ⟨k, by ring⟩⟩
  · unfold claim8; intro n h
    obtain ⟨k, rfl⟩ := natural h
    have h1 : (k : ℝ) + 1 + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    have h2 : (k : ℝ) + 1 - 1 = ((k : ℕ) : ℝ) := by ring
    show ((k : ℝ) + 1) * Leanify.Prelude.factorial ((k : ℝ) + 1 + 1) =
      ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1 + 1) * Leanify.Prelude.factorial ((k : ℝ) + 1 - 1)
    rw [h1, h2]
    unfold Leanify.Prelude.factorial
    rw [Nat.floor_natCast, Nat.floor_natCast, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

/- inverses -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro G _ a b
  group⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro G _ a b
  group⟩

/- values -/
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ f x y h
  rw [h]⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ f x y h
  rw [h]⟩

/- polynomials -/
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ p x y h
  rw [h]⟩

end BracketPowers.Proofs
