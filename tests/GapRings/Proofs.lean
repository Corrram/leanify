import GapRings.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRings.Proofs
open GapRings Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ a; exact add_idem a⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ a b; exact mul_comm a b⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ a; exact add_idem a⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro Q _ _ _ a b c; exact mul_assoc a b c⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro Q _ _ _ a b c; exact add_assoc a b c⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ a b; exact mul_comm a b⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ a b c; exact mul_assoc a b c⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ a; exact one_mul a⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ a b c; exact mul_sub a b c⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ a b; exact mul_comm a b⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ a; exact mul_one a⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ x y z; exact LeftPreLieRing.assoc_symm' x y z⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ x y z; exact RightPreLieRing.assoc_symm' x y z⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ a b c; exact mul_add a b c⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ _ a b; exact IsJordan.lmul_comm_rmul a b⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro R _ _ a b; exact mul_comm a b⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ _ a; exact IsSemireal.one_add_ne_zero (IsSumSq.mul_self a)⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ a; rfl⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ a; rfl⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro S _ _ a b c; exact mul_assoc a b c⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro M _ _ _ a; exact mul_one a⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro R _ a; exact IsSumSq.mul_self a⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro R _ a ha; exact IsSumNonzeroSq.sq ha⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro R _ a h; exact h⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro K _ A _ _ a r h; exact spectrum_subset_quasispectrum K a h⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro K _ A _ _ a r h hs; exact hs h⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro R _ f; exact Polynomial.reverse_leadingCoeff f⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro K _ _ _ f; exact Nat.cast_nonneg _⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro R _ a b c; rfl⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro K _ _; exact_mod_cast ringExpChar.eq_one K⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro K _ _ a; exact mul_one a⟩

end GapRings.Proofs
