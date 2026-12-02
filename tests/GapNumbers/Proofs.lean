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

end GapNumbers.Proofs
