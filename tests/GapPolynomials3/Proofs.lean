import GapPolynomials3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPolynomials3.Proofs
open GapPolynomials3 Leanify.Types

theorem isNat_of {x : ℝ} (hi : Leanify.Prelude.isInt x) (h0 : 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨k, rfl⟩ := hi
  have hk : (0 : ℤ) ≤ k := by exact_mod_cast h0
  exact ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ n hn; exact Polynomial.cyclotomic'.monic _ K⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ f g d hd; exact Polynomial.hilbertPoly_add_left f g _⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ f x h
  exact Polynomial.isFixedPt_newtonMap_of_aeval_eq_zero (by rw [Polynomial.coe_aeval_eq_eval]; exact h)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ f q hq h; exact ⟨f, h, 0, by simp⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ u v w k hk m hm n hn
  obtain ⟨k', rfl⟩ := isNat_of hk.1 hk.2
  obtain ⟨m', rfl⟩ := isNat_of hm.1.1 hm.1.2
  obtain ⟨n', rfl⟩ := isNat_of hn.1.1 hn.1.2
  have h1 : k' < m' := by exact_mod_cast hm.2
  have h2 : m' < n' := by exact_mod_cast hn.2
  show (Polynomial.trinomial ⌊(k' : ℝ)⌋₊ ⌊(m' : ℝ)⌋₊ ⌊(n' : ℝ)⌋₊ u v w).coeff ⌊(n' : ℝ)⌋₊ = w
  simp only [Nat.floor_natCast]
  exact Polynomial.trinomial_leading_coeff' h1 h2⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ _ d hd k hk
  obtain ⟨d', rfl⟩ := isNat_of hd.1 hd.2
  show ((Polynomial.preHilbertPoly K ⌊(d' : ℝ)⌋₊ ⌊k⌋₊).natDegree : ℝ) = d'
  rw [Nat.floor_natCast, Polynomial.natDegree_preHilbertPoly]⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ A _ _ f g x; exact Polynomial.smeval_add R f g x⟩

end GapPolynomials3.Proofs
