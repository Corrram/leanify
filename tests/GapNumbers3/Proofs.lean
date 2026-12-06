import GapNumbers3.Article

/-! # Proofs of the definitions and the claims of `article.tex`

Each claim is a lemma of Mathlib about its counting number or function of natural numbers,
read at the real numbers: a nonnegative integer `x` is a natural number `n`, and
`⌊(n : ℝ)⌋₊ = n`.

* `definedK : wellDefinedK`: the notations are well defined.
* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNumbers3.Proofs
open GapNumbers3 Leanify

/-- A nonnegative integer is a natural number. -/
theorem nat_of {x : ℝ} (hi : Prelude.isInt x) (h0 : 0 ≤ x) : ∃ n : ℕ, x = n := by
  obtain ⟨k, rfl⟩ := hi
  have hk : (0 : ℤ) ≤ k := by exact_mod_cast h0
  exact ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]⟩

/-- A prime of the vocabulary (an integer `p ≥ 2` whose factorizations into natural numbers
are trivial) is a prime of Mathlib. -/
theorem prime_of {x : ℝ} (h : Prelude.isInt x ∧ 2 ≤ x ∧
    ∀ z s : ℝ, (Prelude.isNat z ∧ Prelude.isNat s) ∧ z * s = x → z = 1 ∨ s = 1) :
    ∃ p : ℕ, p.Prime ∧ x = p := by
  obtain ⟨hi, h2, hp⟩ := h
  obtain ⟨n, rfl⟩ := nat_of hi (by linarith)
  refine ⟨n, Nat.prime_def.mpr ⟨by exact_mod_cast h2, fun m ⟨k, hk⟩ => ?_⟩, rfl⟩
  rcases hp m k ⟨⟨⟨m, rfl⟩, ⟨k, rfl⟩⟩, by rw [hk]; push_cast; ring⟩ with h | h
  · left; exact_mod_cast h
  · right
    have hk1 : k = 1 := by exact_mod_cast h
    subst hk1
    simpa using hk.symm

/-- The conditions on numerals: integrality and inequalities. -/
macro "numerals" : tactic => `(tactic| repeat' (first
  | exact Prelude.isInt_ofNat _ | exact Prelude.isInt_zero | exact Prelude.isInt_one
  | apply And.intro | norm_num))

theorem defined0 : wellDefined0 := trivial
theorem defined1 : wellDefined1 := trivial
theorem defined2 : wellDefined2 := trivial
theorem defined3 : wellDefined3 := trivial
theorem defined4 : wellDefined4 := trivial
theorem defined5 : wellDefined5 := trivial
theorem defined6 : wellDefined6 := trivial
theorem defined7 : wellDefined7 := trivial
theorem defined8 : wellDefined8 := trivial

theorem proof0 : obligation0 := ⟨by numerals, by
  unfold claim0; simp only [Combinatorics.superFactorial]
  rw [show ⌊(2:ℝ)⌋₊ = 2 by norm_num, Nat.superFactorial_two]
  norm_num⟩
theorem proof1 : obligation1 := ⟨fun x h => by
    obtain ⟨n, rfl⟩ := nat_of h.1 h.2
    exact ⟨⟨⟨(n : ℤ) + 1, by simp⟩, by positivity⟩, ⟨n + 1, by simp⟩, h⟩,
  fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1 h.2
  unfold n0 Combinatorics.superFactorial Prelude.factorial
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by norm_num, Nat.floor_natCast, Nat.floor_natCast,
    Nat.superFactorial_succ]
  push_cast; ring⟩
theorem proof2 : obligation2 := ⟨by numerals, by
  unfold claim2; simp only [Combinatorics.largeSchroder]
  rw [show ⌊(2:ℝ)⌋₊ = 2 by norm_num, Nat.largeSchroder_two]
  norm_num⟩
theorem proof3 : obligation3 := ⟨fun _ h => ⟨h.1, h.2.le⟩, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1 h.2.le
  have hn : n ≠ 0 := by have : (0:ℝ) < n := h.2; exact_mod_cast this.ne'
  obtain ⟨k, hk⟩ := Nat.even_largeSchroder hn
  refine ⟨(k : ℝ), ⟨k, by simp⟩, ?_⟩
  simp only [Combinatorics.largeSchroder, Nat.floor_natCast, hk]
  push_cast; ring⟩
theorem proof4 : obligation4 := ⟨fun _ h => ⟨⟨h.1.add Prelude.isInt_one, by linarith [h.2]⟩, h.1, h.2.le⟩,
  fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1 h.2.le
  have hn : n ≠ 0 := by have : (0:ℝ) < n := h.2; exact_mod_cast this.ne'
  unfold n1 n2 Combinatorics.largeSchroder Combinatorics.smallSchroder
  rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by norm_num, Nat.floor_natCast, Nat.floor_natCast]
  exact_mod_cast Nat.two_mul_smallSchroder_succ hn⟩
theorem proof5 : obligation5 := ⟨fun _ h => ⟨⟨Prelude.isInt_one, zero_le_one⟩, h⟩, fun x h => by
  obtain ⟨m, rfl⟩ := nat_of h.1 h.2
  simp [Combinatorics.uniformBell, Nat.uniformBell_one_right]⟩
theorem proof6 : obligation6 := ⟨by numerals, by
  unfold claim6; simp only [Arithmetic.bitLength]
  rw [show ⌊(8:ℝ)⌋₊ = 2 ^ 3 by norm_num, Nat.size_pow]
  norm_num⟩
theorem proof7 : obligation7 := ⟨fun x hx y hy => by
    obtain ⟨a, rfl⟩ := nat_of hx.1 hx.2
    obtain ⟨b, rfl⟩ := nat_of hy.1 hy.2
    refine ⟨⟨hy, hx⟩, ?_, ?_⟩ <;> simp only [n3, Arithmetic.pair, Nat.floor_natCast]
    · exact ⟨Nat.pair a b, by simp⟩
    · positivity,
  fun x hx y hy => by
  obtain ⟨a, rfl⟩ := nat_of hx.1 hx.2
  obtain ⟨b, rfl⟩ := nat_of hy.1 hy.2
  simp [n4, n3, Arithmetic.unpairFst, Arithmetic.pair, Nat.unpair_pair]⟩
theorem proof8 : obligation8 := ⟨fun x hx y hy => by
    obtain ⟨a, rfl⟩ := nat_of hx.1 hx.2
    obtain ⟨b, rfl⟩ := nat_of hy.1 hy.2
    refine ⟨⟨hy, hx⟩, ?_, ?_⟩ <;> simp only [n3, Arithmetic.pair, Nat.floor_natCast]
    · exact ⟨Nat.pair a b, by simp⟩
    · positivity,
  fun x hx y hy => by
  obtain ⟨a, rfl⟩ := nat_of hx.1 hx.2
  obtain ⟨b, rfl⟩ := nat_of hy.1 hy.2
  simp [n5, n3, Arithmetic.unpairSnd, Arithmetic.pair, Nat.unpair_pair]⟩

theorem proof9 : obligation9 := ⟨fun _ h => ⟨h.1.neg, h⟩, fun x h => by
  obtain ⟨p, hp, rfl⟩ := prime_of h
  have := Fact.mk hp
  unfold n6 Arithmetic.padicValZ
  rw [Nat.floor_natCast, show ⌊-(p : ℝ)⌋ = -(p : ℤ) by
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.floor_intCast],
    show padicValInt p (-(p : ℤ)) = padicValInt p p by simp [padicValInt], padicValInt.self hp.one_lt]
  simp⟩
theorem proof10 : obligation10 := ⟨fun x h => by
    have hx : x ≠ 0 := ne_of_gt (by linarith [h.2.1])
    exact ⟨hx, ⟨1, Prelude.isInt_one, x, h.1, hx, rfl⟩, h, hx⟩,
  fun x h => by
  obtain ⟨p, hp, rfl⟩ := prime_of h
  have := Fact.mk hp
  unfold n7 Arithmetic.padicValQ
  rw [Nat.floor_natCast, show (1 / (p : ℝ)) = (((p : ℚ)⁻¹ : ℚ) : ℝ) by simp, Arithmetic.toRat_cast,
    padicValRat.inv, padicValRat.self hp.one_lt]
  norm_num⟩
theorem proof11 : obligation11 := ⟨fun x h => by
    have hx : x ≠ 0 := ne_of_gt (by linarith [h.2.1])
    exact ⟨⟨⟨x, h.1, 1, Prelude.isInt_one, one_ne_zero, (div_one x).symm⟩, h⟩, hx⟩,
  fun x h => by
  obtain ⟨p, hp, rfl⟩ := prime_of h
  have := Fact.mk hp
  unfold n8 Arithmetic.padicNormQ
  rw [Nat.floor_natCast, show ((p : ℝ)) = ((p : ℚ) : ℝ) by simp, Arithmetic.toRat_cast,
    padicNorm.padicNorm_p_of_prime]
  simp⟩
theorem proof12 : obligation12 := ⟨fun _ h => ⟨h.pow 2, by positivity⟩, fun x h => by
  obtain ⟨k, rfl⟩ := h
  unfold Arithmetic.intSqrt
  rw [show ((k : ℝ) ^ 2) = ((k * k : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast, Int.sqrt_eq]
  simp⟩

end GapNumbers3.Proofs
