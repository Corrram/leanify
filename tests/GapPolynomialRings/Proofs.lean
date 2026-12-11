import GapPolynomialRings.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, or about a graph, a
matrix or a polynomial built on such types, so its statement is Mathlib's and its proof is an
instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPolynomialRings.Proofs
open GapPolynomialRings Leanify.Types

/-- A nonnegative integer is a natural number. -/
theorem isNat_of {x : ℝ} (hi : Leanify.Prelude.isInt x) (h0 : 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨k, rfl⟩ := hi
  have hk : (0 : ℤ) ≤ k := by exact_mod_cast h0
  exact ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ f g; exact_mod_cast Polynomial.eraseLead_natDegree_le_aux⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ f g; exact_mod_cast Polynomial.natDegree_divX_le⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro n hn R _ f g; exact Polynomial.erase_same f _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ f g n hn a; exact Polynomial.coeff_update_same f _ a⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro n hn R _ f g; exact Polynomial.reflect_add f g _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ f g; show Polynomial.contract ⌊(1:ℝ)⌋₊ f = f; rw [Nat.floor_one]; exact Polynomial.contract_one⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ f g h; exact h.trailingCoeff⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ f g h
  have h0 : f.natDegree = 0 := by exact_mod_cast h
  show f.nextCoeffUp = 0
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; exact Polynomial.nextCoeffUp_C_eq_zero _⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ f g; simp [Polynomial.cancelLeads]⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro K _ L _ _ f; exact Polynomial.rootSet_finite f L⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro K _ L _ _ a; exact Polynomial.annIdealGenerator_eq_minpoly K a⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro K _ f; exact Polynomial.irreducible_factor f⟩
theorem proof12 : obligation12 := ⟨by
    unfold meaningful12; intro K _ a x n hn _
    exact ⟨isNat_of hn.1 (by linarith [hn.2]), isNat_of hn.1 (by linarith [hn.2])⟩, by
  unfold claim12; intro K _ a x n hn h; exact (Polynomial.mem_nthRootsFinset (Nat.floor_pos.mpr hn.2) a).mp h⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ f g a h; obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp h; exact Polynomial.mem_support_iff.mp hn⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ f; exact Polynomial.supNorm_nonneg f⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro R _ n hn k hk
  obtain ⟨a, rfl⟩ := hn.1
  obtain ⟨b, rfl⟩ := hk.1
  have ha : (0 : ℤ) ≤ a := by exact_mod_cast hn.2
  have hab : a < b := by exact_mod_cast hk.2
  lift a to ℕ using ha
  lift b to ℕ using (by omega)
  simp only [Int.cast_natCast, Nat.floor_natCast]
  rw [bernsteinPolynomial.eq_zero_of_lt _ (by exact_mod_cast hab)]
  simp⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _; show Polynomial.Chebyshev.C R ⌊(1:ℝ)⌋ = Polynomial.Chebyshev.S R ⌊(1:ℝ)⌋; rw [Int.floor_one, Polynomial.Chebyshev.C_one, Polynomial.Chebyshev.S_one]⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro R _ a k hk; show Polynomial.dickson ⌊k⌋₊ a ⌊(1:ℝ)⌋₊ = Polynomial.Chebyshev.S R ⌊(1:ℝ)⌋; rw [Nat.floor_one, Int.floor_one, Polynomial.dickson_one, Polynomial.Chebyshev.S_one]⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro K _ f g h
  have h1 : 1 ≤ g.natDegree := by exact_mod_cast h
  have h2 : g.natDegree ≠ 0 := by omega
  exact_mod_cast Polynomial.natDegree_mod_lt f h2⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro K _ f g; exact_mod_cast Polynomial.natDegree_le_natDegree (Polynomial.degree_div_le f g)⟩

end GapPolynomialRings.Proofs
