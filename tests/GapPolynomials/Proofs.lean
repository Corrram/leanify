import GapPolynomials.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPolynomials.Proofs
open GapPolynomials Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ f g h; exact h.leadingCoeff⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ f g a; exact Polynomial.eval_add⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ f g a; exact Polynomial.eval_mul⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ f g h; exact h.1.mul h.2⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ f g; exact_mod_cast Polynomial.natDegree_comp_le⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ f g; exact_mod_cast Polynomial.natTrailingDegree_le_natDegree f⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ f g h; exact_mod_cast Polynomial.natDegree_modByMonic_le f h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ f g h
  have := Polynomial.natDegree_divByMonic f h
  exact_mod_cast this ▸ Nat.sub_le _ _⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ f g; exact_mod_cast Polynomial.reverse_natDegree_le f⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ f g; exact_mod_cast Polynomial.mirror_natDegree f⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ f g h; exact h.monic⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ f g h; exact h.isPrimitive⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ f g
  exact_mod_cast (Polynomial.natDegree_derivative_le f).trans (Nat.sub_le _ _)⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro n _ R _ f g; exact Polynomial.coeff_add f g _⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ f g a; exact Iff.rfl⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro K _ f h; exact h.squarefree⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro K _ f h
  have h1 : f.natDegree = 1 := by exact_mod_cast h
  exact Polynomial.Splits.of_degree_eq_one ((Polynomial.degree_eq_iff_natDegree_eq_of_pos one_pos).mpr h1)⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro K _ f; exact_mod_cast Polynomial.natSepDegree_le_natDegree f⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro K _ f h; exact_mod_cast h.natDegree_pos⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro R _ n _; exact Polynomial.cyclotomic.monic _ R⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro R _ _ n _; exact monic_ascPochhammer R _⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro R _ _ n _; exact monic_descPochhammer R _⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro K _ L _ _ a
  by_cases hx : IsIntegral K a
  · exact Or.inr (minpoly.monic hx)
  · left; simp [minpoly.eq_zero hx]⟩

end GapPolynomials.Proofs
