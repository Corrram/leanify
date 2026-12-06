import GapArithmetic3.Article

/-! # Proofs of the claims of `article.tex`

Each claim is a lemma of Mathlib about its function or predicate of natural numbers, read at
the real numbers: a nonnegative integer `x` is a natural number `n`, and `⌊(n : ℝ)⌋₊ = n`.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapArithmetic3.Proofs
open GapArithmetic3 Leanify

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

theorem proof0 : obligation0 := ⟨by numerals, by
  unfold claim0; simp only [Arithmetic.natLog]
  rw [show ⌊(10:ℝ)⌋₊ = 10 by norm_num, show ⌊(100:ℝ)⌋₊ = 10 ^ 2 by norm_num, Nat.log_pow (by norm_num)]
  norm_num⟩
theorem proof1 : obligation1 := ⟨by numerals, by
  unfold claim1; simp only [Arithmetic.natClog]
  rw [show ⌊(10:ℝ)⌋₊ = 10 by norm_num, show ⌊(100:ℝ)⌋₊ = 10 ^ 2 by norm_num, Nat.clog_pow _ _ (by norm_num)]
  norm_num⟩
theorem proof2 : obligation2 := ⟨fun _ h => h.1, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1.1 h.1.2
  simp only [Arithmetic.primeCountingLt, Nat.floor_natCast]
  rw [Nat.primeCounting'_eq_zero_iff.mpr (by exact_mod_cast h.2)]
  simp⟩
theorem proof3 : obligation3 := ⟨fun _ h => ⟨h.1, by linarith [h.2.1]⟩, fun x h => by
  obtain ⟨p, hp, rfl⟩ := prime_of h
  simp only [Arithmetic.properDivisorSum, Nat.floor_natCast]
  rw [Nat.sum_properDivisors_eq_one_iff_prime.mpr hp]
  simp⟩
theorem proof4 : obligation4 := ⟨fun _ h => ⟨h.1, by linarith [h.2.1]⟩, fun x h => by
  obtain ⟨p, hp, rfl⟩ := prime_of h
  simp [Arithmetic.numProperDivisors, hp.properDivisors]⟩
theorem proof5 : obligation5 := ⟨fun _ h => ⟨h.1, h.2.1⟩, fun x h => by
  obtain ⟨p, hp, rfl⟩ := prime_of h
  simp [Arithmetic.maxPrimeFac, hp.maxPrimeFac_eq_self]⟩
theorem proof6 : obligation6 := ⟨fun _ h => h, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1 (by linarith [h.2])
  simp only [Arithmetic.maxPrimeFac, Nat.floor_natCast]
  exact_mod_cast Nat.maxPrimeFac_le⟩
theorem proof7 : obligation7 := ⟨trivial, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1 h.2
  simp only [Arithmetic.lcmUpto, Nat.floor_natCast]
  exact_mod_cast Nat.lcmUpto_pos n⟩
theorem proof8 : obligation8 := ⟨by numerals, by
  unfold claim8; simp only [Arithmetic.nthRoot]
  rw [show ⌊(2:ℝ)⌋₊ = 2 by norm_num, show ⌊(10:ℝ)⌋₊ = 10 by norm_num, show Nat.nthRoot 2 10 = 3 by decide]
  norm_num⟩
theorem proof9 : obligation9 := ⟨fun _ h => ⟨h, Prelude.isInt_zero, le_refl _⟩, fun x _ => by
  simp [Arithmetic.gcdA, Nat.gcdA_zero_left]⟩
theorem proof10 : obligation10 := ⟨fun _ h => ⟨h, Prelude.isInt_zero, le_refl _⟩, fun x _ => by
  simp [Arithmetic.gcdB, Nat.gcdB_zero_left]⟩
theorem proof11 : obligation11 := ⟨⟨Prelude.isInt_one, one_pos⟩, by
  unfold claim11; simp [Arithmetic.abundancyIndex, Nat.abundancyIndex]⟩
theorem proof12 : obligation12 := ⟨trivial, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1.1 h.1.2
  have hc : Nat.IsCarmichael n := by simpa [Arithmetic.IsCarmichaelNumber] using h.2
  exact_mod_cast hc.two_lt⟩
theorem proof13 : obligation13 := ⟨trivial, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1.1 h.1.2
  have hc : Nat.IsCarmichael n := by simpa [Arithmetic.IsCarmichaelNumber] using h.2
  obtain ⟨k, hk⟩ := hc.odd
  exact ⟨(k : ℝ), ⟨k, by simp⟩, by rw [hk]; norm_num⟩⟩
theorem proof14 : obligation14 := ⟨trivial, fun x hx y hy => by
  obtain ⟨p, hp, rfl⟩ := prime_of hx
  obtain ⟨q, hq, rfl⟩ := prime_of hy
  refine ⟨⟨⟨(p : ℤ) * q, by push_cast; ring⟩, by positivity⟩, ?_⟩
  simp only [Arithmetic.IsSemiprimeNumber]
  rw [← Nat.cast_mul, Nat.floor_natCast]
  exact Nat.Prime.mul_isAlmostPrime_two hp hq⟩
theorem proof15 : obligation15 := ⟨trivial, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1.1 h.1.2
  have hw : Nat.Weird n := by simpa [Arithmetic.IsWeirdNumber] using h.2
  exact_mod_cast hw.pos⟩
theorem proof16 : obligation16 := ⟨trivial, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1.1 h.1.2
  have hw : Nat.Pseudoperfect n := by simpa [Arithmetic.IsPseudoperfectNumber] using h.2
  exact_mod_cast hw.1⟩
theorem proof17 : obligation17 := ⟨trivial, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1.1 h.1.2
  have hw : Nat.Pseudoperfect n := by simpa [Arithmetic.IsPseudoperfectNumber] using h.2
  exact_mod_cast hw.1⟩
theorem proof18 : obligation18 := ⟨trivial, fun x _ y _ h => by
  obtain ⟨n, rfl⟩ := nat_of h.1.1.1 h.1.1.2
  have hf : Nat.FermatPsp n ⌊x⌋₊ := by simpa [Arithmetic.IsFermatPseudoprime] using h.2
  exact_mod_cast hf.2.2⟩
theorem proof19 : obligation19 := ⟨trivial, fun _ _ h => ⟨h.1, (show Nat.FermatPsp _ _ from h.2).1⟩⟩
theorem proof20 : obligation20 := ⟨trivial, fun x h => by
  obtain ⟨p, hp, rfl⟩ := prime_of h
  refine ⟨⟨⟨⟨p, by simp⟩, by positivity⟩, Prelude.isInt_one, zero_le_one⟩, ?_⟩
  simp only [Arithmetic.IsAlmostPrimeOf, Nat.floor_natCast, Nat.floor_one]
  exact hp.isAlmostPrime_one⟩
theorem proof21 : obligation21 := ⟨trivial, fun x h => by
  obtain ⟨k, rfl⟩ := h.1
  have hd : Int.IsFundamentalDiscr k := by simpa [Arithmetic.IsFundamentalDiscriminant] using h.2
  exact_mod_cast hd.ne_zero⟩
theorem proof22 : obligation22 := ⟨fun _ hx _ hy => ⟨hy, hx, Prelude.isInt_ofNat 2, by norm_num⟩,
  fun x hx y hy => by
  obtain ⟨m, rfl⟩ := nat_of hx.1 hx.2
  obtain ⟨k, rfl⟩ := nat_of hy.1 hy.2
  simp [Arithmetic.hyperop, hyperoperation_two]⟩
theorem proof23 : obligation23 := ⟨fun _ hx _ hy => ⟨hy.1, hx⟩, fun x hx y hy => by
  obtain ⟨a, rfl⟩ := nat_of hx.1 hx.2
  obtain ⟨b, rfl⟩ := nat_of hy.1.1 hy.1.2
  have hab : a < b := by exact_mod_cast hy.2
  simp only [Arithmetic.pair, Nat.floor_natCast, Nat.pair, hab, ↓reduceIte]
  push_cast; ring⟩
theorem proof24 : obligation24 := ⟨⟨Prelude.isInt_zero, le_refl _⟩, by
  unfold claim24
  simp only [Arithmetic.lucasLehmer, Nat.floor_zero, show LucasLehmer.s 0 = 4 by decide]
  norm_num⟩
theorem proof25 : obligation25 := ⟨⟨Prelude.isInt_one, zero_le_one⟩, by
  unfold claim25
  simp only [Arithmetic.lucasLehmer, Nat.floor_one, show LucasLehmer.s 1 = 14 by decide]
  norm_num⟩

theorem proof26 : obligation26 := ⟨fun _ h =>
    ⟨⟨⟨Prelude.isInt_ofNat 2, le_refl _⟩, h.2⟩, ⟨Prelude.isInt_ofNat 2, le_refl _⟩, h⟩, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1 h.2.le
  simp only [Arithmetic.intLog, Arithmetic.natLog, Nat.floor_natCast, Int.log_natCast, Int.cast_natCast]⟩
theorem proof27 : obligation27 := ⟨fun _ h =>
    ⟨⟨⟨Prelude.isInt_ofNat 2, le_refl _⟩, h.2⟩, ⟨Prelude.isInt_ofNat 2, le_refl _⟩, h⟩, fun x h => by
  obtain ⟨n, rfl⟩ := nat_of h.1 h.2.le
  simp only [Arithmetic.intClog, Arithmetic.natClog, Nat.floor_natCast, Int.clog_natCast, Int.cast_natCast]⟩

end GapArithmetic3.Proofs
