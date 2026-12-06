import GapNumbers.Article

/-! # Proofs of the definition and the claims of `article.tex`

Each claim is a lemma of Mathlib about its function, read at the real or complex numbers.

* `defined0 : wellDefined0`: the notation `c_n` is well defined.
* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNumbers.Proofs
open GapNumbers Leanify

theorem defined0 : wellDefined0 := trivial

/-- A nonnegative integer is a natural number. -/
theorem isNat_of {x : ℝ} (hi : Prelude.isInt x) (h0 : 0 ≤ x) : Prelude.isNat x := by
  obtain ⟨k, rfl⟩ := hi
  have hk : (0 : ℤ) ≤ k := by exact_mod_cast h0
  exact ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]⟩

theorem proof0 : obligation0 := ⟨trivial, fun x => Real.sinh_arsinh x⟩
theorem proof1 : obligation1 := ⟨trivial, Real.arsinh_zero⟩
theorem proof2 : obligation2 := ⟨trivial, fun _ hx => Real.cosh_arcosh hx⟩
theorem proof3 : obligation3 := ⟨trivial, fun _ hx => Real.tanh_artanh ⟨hx.1, hx.2⟩⟩
theorem proof4 : obligation4 := ⟨trivial, fun x => by
  unfold Leanify.Complex.powNat
  norm_num⟩
theorem proof5 : obligation5 := ⟨trivial, fun x => by
  rw [mul_comm Complex.I x, Complex.exp_mul_I]
  ring⟩
theorem proof6 : obligation6 := ⟨trivial, fun _ _ => by
  unfold n0 Combinatorics.centralBinom
  exact_mod_cast Nat.centralBinom_pos _⟩
theorem proof7 : obligation7 := ⟨⟨⟨5, by norm_num⟩, by norm_num⟩, by
  unfold claim7 Combinatorics.doubleFactorial
  norm_num [Nat.doubleFactorial]⟩
theorem proof8 : obligation8 := ⟨fun _ h => ⟨⟨h, h⟩, isNat_of h.1 h.2⟩, fun x _ => by
  unfold Combinatorics.descFactorial Prelude.factorial
  rw [Nat.descFactorial_self]⟩
theorem proof9 : obligation9 := ⟨fun _ h => ⟨⟨h, Prelude.isInt_one, zero_le_one⟩, isNat_of h.1 h.2⟩, fun x _ => by
  unfold Combinatorics.ascFactorial Prelude.factorial
  rw [Nat.floor_one, Nat.one_ascFactorial]⟩

theorem proof10 : obligation10 := ⟨trivial, fun x => by
  unfold Leanify.Complex.powNat
  norm_num⟩
theorem proof11 : obligation11 := ⟨trivial, fun _ hx => Complex.exp_log hx⟩
theorem proof12 : obligation12 := ⟨trivial, fun x _ => Complex.neg_pi_lt_arg x⟩
theorem proof13 : obligation13 := ⟨trivial, fun x _ => Complex.arg_le_pi x⟩
theorem proof14 : obligation14 := ⟨trivial, fun _ hx => Complex.tan_mul_cos hx⟩

theorem proof15 : obligation15 := ⟨fun _ h => ⟨⟨by norm_num, by norm_num⟩, by linarith⟩, fun _ hx =>
  Real.logb_pos (by norm_num) hx⟩
theorem proof16 : obligation16 := ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, Real.logb_one⟩
theorem proof17 : obligation17 := ⟨⟨⟨5, by norm_num⟩, by norm_num⟩, by
  unfold claim17 Leanify.Arithmetic.primorial
  rw [show ⌊(5:ℝ)⌋₊ = 5 by norm_num, show primorial 5 = 30 by decide]
  norm_num⟩
theorem proof18 : obligation18 := ⟨⟨⟨by norm_num, ⟨15, by norm_num⟩, 7, ⟨7, by norm_num⟩, by norm_num⟩, ⟨2, by norm_num⟩⟩, by
  unfold claim18 Leanify.Arithmetic.jacobi
  rw [show ⌊(2:ℝ)⌋ = 2 by norm_num, show ⌊(15:ℝ)⌋₊ = 15 by norm_num, jacobiSym.at_two (by decide : Odd 15)]
  simp⟩
theorem proof19 : obligation19 := ⟨⟨⟨⟨3, by norm_num⟩, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩, by
  unfold claim19 Leanify.Arithmetic.ack
  rw [show ⌊(2:ℝ)⌋₊ = 2 by norm_num, show ⌊(3:ℝ)⌋₊ = 3 by norm_num, show _root_.ack 2 3 = 9 by rw [ack_two]]
  norm_num⟩
theorem proof20 : obligation20 := ⟨trivial, by
  unfold claim20 Leanify.Arithmetic.nthPrime
  intro x _
  rw [not_lt]
  exact_mod_cast (Nat.prime_nth_prime _).two_le⟩

end GapNumbers.Proofs
