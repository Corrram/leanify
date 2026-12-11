import GapSortKN4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKN4.Proofs
open GapSortKN4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ X a m p h; subst h; have := Classical.decEq X; rw [MvPolynomial.coeff_monomial]; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact Finset.finite_toSet _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ X p m h; exact MvPolynomial.coeff_mem_coeffs m h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ X p m h; exact MvPolynomial.mem_support_iff.mpr h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; exact ⟨1, by norm_num, MvPolynomial.isHomogeneous_X _ _⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ X p i; exact_mod_cast MvPolynomial.degreeOf_le_totalDegree p i⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ X p q m h; subst h; exact MvPolynomial.coeff_modMonomial_of_le _ le_rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ X a i m p q hp hq; subst hp; subst hq; simp⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ X a p h; subst h; exact MvPolynomial.IsSymmetric.C a⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ X a p h; subst h; simp [MvPolynomial.degrees_C]⟩

end GapSortKN4.Proofs
