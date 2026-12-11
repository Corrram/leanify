import GapRingTheory3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRingTheory3.Proofs
open GapRingTheory3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _ x; exact ValuativeRel.vle_refl x⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ _ x y h; exact ValuativeRel.vlt.vle h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ _ x y h; exact ValuativeRel.veq.symm h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ _ _ x; exact ValuativeRel.vle_refl x⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ _ _ x; exact ValuativeRel.vle_refl x⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ _ _ x; exact ValuativeRel.vle_refl x⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ _ _ _ x y h; exact (ValuativePreorder.vle_iff_le x y).2 h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro A _ _ B _ _ _ _ x; exact ValuativeRel.vle_refl x⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ _ a; show Ring.choose a ⌊(0:ℝ)⌋₊ = 1; rw [Nat.floor_zero]; exact Ring.choose_zero_right a⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ _ a; show Ring.multichoose a ⌊(1:ℝ)⌋₊ = a; rw [Nat.floor_one]; exact Ring.multichoose_one_right a⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ a; show QuadraticAlgebra.discr a 0 = 4 * a; simp [QuadraticAlgebra.discr]⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro K _ x y; show ((Lagrange.basisDivisor x y).natDegree : ℝ) ≤ 1
  by_cases h : x = y
  · subst h; rw [Lagrange.natDegree_basisDivisor_self]; norm_num
  · rw [Lagrange.natDegree_basisDivisor_of_ne h]; norm_num⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro K _ _ a; exact add_zero a⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ A _ _ a r h; exact Ring.inverse_non_unit _ (spectrum.mem_iff.1 h)⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ h; have := h.out; exact nontrivial_of_hasRankNullity R⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro R _ A _ _ x _; exact add_zero x⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ A _ _ x _; exact add_zero x⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro R _ A _ _ a b h; exact Bialgebra.IsPrimitiveElem.commutator h.1 h.2⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro K _ L _ _ A hA B hB; exact AlgebraicIndepOn.mono hA hB⟩

theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro R _ A _ _ a h; exact h⟩
end GapRingTheory3.Proofs
