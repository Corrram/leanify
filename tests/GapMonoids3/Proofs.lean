import GapMonoids3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonoids3.Proofs
open GapMonoids3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _; obtain ⟨u, hu⟩ := IsUnital.isUnital (A := R); exact ⟨u, (hu u).1⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ _ u; exact IsNotUnital.isNotUnital u⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ _ a b c h; exact mul_left_cancel h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro M _ _ a b c h; exact add_left_cancel h⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro L _ _ _ x y z h; exact Quantale.leftMulResiduation_le_iff_mul_le.mpr h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro L _ _ _ x y z h; exact Quantale.rightMulResiduation_le_iff_mul_le.mpr h⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro L _ _ _ x y z h; exact AddQuantale.leftAddResiduation_le_iff_add_le.mpr h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro L _ _ _ x y z h; exact AddQuantale.rightAddResiduation_le_iff_add_le.mpr h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro M _ a b; exact RightDvd.mul_self a b⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ b
  classical
  exact EuclideanDomain.gcdA_zero_left⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ b
  classical
  exact EuclideanDomain.gcdB_zero_left⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro G _ X _ _ g x y h; exact IsLeftCancelSMul.left_cancel g x y h⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro G _ X _ _ g x h; exact IsCancelSMul.eq_one_of_smul h⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ L _ _ c x y; exact smul_mul_assoc c x y⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ L _ _ c x y; exact mul_smul_comm c x y⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro R _ L _ _ c x y; exact smul_mul_assoc c x y⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ M _ _ _ c x h; exact eq_zero_or_eq_zero_of_smul_eq_zero h⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro V _ A _ p; exact Equiv.pointReflection_self p⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro R _ _ _ _ _ a h
  obtain ⟨b, c, hb, hc, rfl⟩ := SelfAdjointDecompose.exists_nonneg_sub_nonneg h
  exact ⟨b, hb, by rw [sub_sub_cancel]; exact hc⟩⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro M _; exact Nat.cast_nonneg _⟩

end GapMonoids3.Proofs
