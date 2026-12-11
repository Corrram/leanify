import GapArithmetic4.Article

/-! # Proofs of the claims of `article.tex`

Each claim is a lemma of Mathlib about its function of natural numbers, integers or rational
numbers, read at the real numbers: a nonnegative integer `x` is a natural number `n`, and
`⌊(n : ℝ)⌋₊ = n`.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapArithmetic4.Proofs
open GapArithmetic4 Leanify

/-- A nonnegative integer is a natural number. -/
theorem nat_of {x : ℝ} (hi : Prelude.isInt x) (h0 : 0 ≤ x) : ∃ n : ℕ, x = n := by
  obtain ⟨k, rfl⟩ := hi
  have hk : (0 : ℤ) ≤ k := by exact_mod_cast h0
  exact ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]⟩

/-- A power of natural numbers, as the vocabulary writes it. -/
theorem zpow_nat (a k : ℕ) : Prelude.zpow (a : ℝ) (k : ℝ) = ((a ^ k : ℕ) : ℝ) := by
  simp [Prelude.zpow]

/-- The conditions on numerals: integrality and inequalities. -/
macro "numerals" : tactic => `(tactic| repeat' (first
  | exact Prelude.isInt_ofNat _ | exact Prelude.isInt_zero | exact Prelude.isInt_one
  | apply And.intro | norm_num))


theorem proof0 : obligation0 := ⟨fun x hx k hk => by
    obtain ⟨a, rfl⟩ := nat_of hx.1 hx.2
    obtain ⟨m, rfl⟩ := nat_of hk.1 (by linarith [hk.2])
    have h0 : (0:ℝ) ≤ (m:ℝ) := by positivity
    have h1 : (0:ℝ) < (m:ℝ) := by linarith [hk.2]
    rw [zpow_nat]
    exact ⟨⟨hk.1, Or.inr h0⟩, ⟨⟨_, Int.cast_natCast _⟩, by positivity⟩, ⟨hk.1, h1⟩, hk.1, Or.inr h0⟩,
  fun x hx k hk => by
    obtain ⟨a, rfl⟩ := nat_of hx.1 hx.2
    obtain ⟨m, rfl⟩ := nat_of hk.1 (by linarith [hk.2])
    have hm : m ≠ 0 := by rintro rfl; norm_num at hk
    rw [zpow_nat]; simp only [Arithmetic.floorRoot, Nat.floor_natCast]
    exact_mod_cast Nat.floorRoot_pow_self hm a⟩
theorem proof1 : obligation1 := ⟨fun x hx k hk => by
    obtain ⟨a, rfl⟩ := nat_of hx.1 hx.2
    obtain ⟨m, rfl⟩ := nat_of hk.1 (by linarith [hk.2])
    have h0 : (0:ℝ) ≤ (m:ℝ) := by positivity
    have h1 : (0:ℝ) < (m:ℝ) := by linarith [hk.2]
    rw [zpow_nat]
    exact ⟨⟨hk.1, Or.inr h0⟩, ⟨⟨_, Int.cast_natCast _⟩, by positivity⟩, ⟨hk.1, h1⟩, hk.1, Or.inr h0⟩,
  fun x hx k hk => by
    obtain ⟨a, rfl⟩ := nat_of hx.1 hx.2
    obtain ⟨m, rfl⟩ := nat_of hk.1 (by linarith [hk.2])
    have hm : m ≠ 0 := by rintro rfl; norm_num at hk
    rw [zpow_nat]; simp only [Arithmetic.ceilRoot, Nat.floor_natCast]
    exact_mod_cast Nat.ceilRoot_pow_self hm a⟩

theorem proof2 : obligation2 := ⟨fun x hx => ⟨by numerals, hx⟩, fun x hx => by
    obtain ⟨n, rfl⟩ := nat_of hx.1 hx.2
    simp [Arithmetic.divMaxPow, Nat.divMaxPow_one_right]⟩
theorem proof3 : obligation3 := ⟨fun x hx k => ⟨hx, fun hk => by
      subst hk; exact ⟨⟨_, Int.cast_natCast _⟩, by simp [Arithmetic.greatestFib]⟩⟩,
  fun x hx k hk => by
    subst hk
    obtain ⟨n, rfl⟩ := nat_of hx.1 hx.2
    simp only [Arithmetic.greatestFib, Combinatorics.fib, Nat.floor_natCast]
    exact_mod_cast Nat.fib_greatestFib_le n⟩

theorem floor12 : ⌊(12:ℝ)⌋ = 12 := by norm_num
theorem floor10 : ⌊(10:ℝ)⌋ = 10 := by norm_num
theorem proof4 : obligation4 := ⟨by numerals, by
  unfold claim4; simp only [Arithmetic.bitAnd, floor12, floor10]
  rw [show Int.land 12 10 = 8 by decide]; norm_num⟩
theorem proof5 : obligation5 := ⟨by numerals, by
  unfold claim5; simp only [Arithmetic.bitOr, floor12, floor10]
  rw [show Int.lor 12 10 = 14 by decide]; norm_num⟩
theorem proof6 : obligation6 := ⟨by numerals, by
  unfold claim6; simp only [Arithmetic.bitXor, floor12, floor10]
  rw [show Int.xor 12 10 = 6 by decide]; norm_num⟩
theorem proof7 : obligation7 := ⟨by numerals, by
  unfold claim7; simp only [Arithmetic.bitDiff, floor12, floor10]
  rw [show Int.ldiff 12 10 = 4 by decide +kernel]; norm_num⟩
theorem proof8 : obligation8 := ⟨True.intro, fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    simp only [Arithmetic.bitNot, Int.floor_intCast]
    cases k with
    | ofNat m => simp [Int.lnot, Int.negSucc_eq]; ring
    | negSucc m => simp [Int.lnot, Int.negSucc_eq]⟩

/-- A quotient of integers is a rational number. -/
theorem rat_of {x : ℝ} (h : ∃ a, Prelude.isInt a ∧ ∃ b, Prelude.isInt b ∧ ¬b = 0 ∧ x = a / b) :
    ∃ q : ℚ, x = q := by
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, rfl⟩ := h
  exact ⟨(a : ℚ) / b, by push_cast; rfl⟩
theorem proof9 : obligation9 := ⟨fun x hx => by
    obtain ⟨q, rfl⟩ := rat_of hx
    refine ⟨(((q * q).num : ℤ) : ℝ), ⟨_, rfl⟩, (((q * q).den : ℤ) : ℝ), ⟨_, rfl⟩, ?_, ?_⟩
    · exact_mod_cast (q * q).den_ne_zero
    · have h := Rat.num_div_den (q * q)
      have h2 : ((q * q : ℚ) : ℝ) = (((q * q).num : ℤ) : ℝ) / (((q * q).den : ℤ) : ℝ) := by
        exact_mod_cast congrArg (fun r : ℚ => (r : ℝ)) h.symm
      rw [← h2]; push_cast; ring,
  fun x hx => by
    obtain ⟨q, rfl⟩ := rat_of hx
    have h : ((q:ℝ) ^ 2) = ((q * q : ℚ) : ℝ) := by push_cast; ring
    simp only [Arithmetic.ratSqrt]
    rw [h, Arithmetic.toRat_cast, Rat.sqrt_eq]; push_cast; rfl⟩
theorem proof10 : obligation10 := ⟨True.intro, fun k hk n hn h => by
    obtain ⟨hd, hap⟩ := h
    refine ⟨hn.1, hd, ?_⟩
    exact ⟨hap.1, hap.2.le⟩⟩

theorem proof11 : obligation11 := ⟨fun a ha n hn x => ⟨⟨ha, hn⟩, fun _ y => ⟨ha, hn⟩⟩,
  fun a ha n hn x hx y hy => by
    subst hx hy
    obtain ⟨A, rfl⟩ := nat_of ha.1 (by linarith [ha.2])
    obtain ⟨N, rfl⟩ := nat_of hn.1 hn.2
    have hA : 1 < A := by have := ha.2; exact_mod_cast (by linarith : (1:ℝ) < A)
    have h1 : 1 < ⌊(A:ℝ)⌋₊ := by simpa using hA
    simp only [Arithmetic.pellX, Arithmetic.pellY, h1, ↓reduceDIte]
    have hfl : ((⌊(A:ℝ)⌋₊ : ℕ) : ℝ) = (A : ℝ) := by rw [Nat.floor_natCast]
    generalize ⌊(N:ℝ)⌋₊ = M
    have key : Pell.xn h1 M * Pell.xn h1 M - (⌊(A:ℝ)⌋₊ * ⌊(A:ℝ)⌋₊ - 1) * Pell.yn h1 M * Pell.yn h1 M = 1 :=
      Pell.pell_eq h1 M
    have hAA : 1 ≤ ⌊(A:ℝ)⌋₊ * ⌊(A:ℝ)⌋₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have key2 : Pell.xn h1 M * Pell.xn h1 M = (⌊(A:ℝ)⌋₊ * ⌊(A:ℝ)⌋₊ - 1) * Pell.yn h1 M * Pell.yn h1 M + 1 := by
      generalize Pell.xn h1 M * Pell.xn h1 M = u at key
      generalize (⌊(A:ℝ)⌋₊ * ⌊(A:ℝ)⌋₊ - 1) * Pell.yn h1 M * Pell.yn h1 M = v at key
      omega
    have key3 := congrArg (fun z : ℕ => (z : ℝ)) key2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hAA, hfl] at key3
    linarith [key3]⟩
theorem proof12 : obligation12 := ⟨by numerals, by
  unfold claim12; simp only [Arithmetic.bernoulliPos]
  rw [show ⌊(1:ℝ)⌋₊ = 1 by norm_num, bernoulli'_one]; norm_num⟩

theorem proof13 : obligation13 := ⟨True.intro, fun k hk n hn h0 => by
    obtain ⟨hi, hd, hs⟩ := hn
    obtain ⟨N, rfl⟩ := nat_of hd.1.1 hd.1.2
    have hs' : ⌊(N:ℝ)⌋₊ ∈ Nat.smoothNumbers ⌊k⌋₊ := hs
    rw [Nat.floor_natCast] at hs'
    exact (Nat.mem_smoothNumbers.mp hs').1 (by exact_mod_cast h0)⟩

end GapArithmetic4.Proofs
