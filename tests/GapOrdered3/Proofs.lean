import GapOrdered3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOrdered3.Proofs
open GapOrdered3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ _ _ _ a b c h; exact mul_le_mul_of_nonneg_left h.2 h.1⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ _ _ _ a b c h; exact mul_le_mul_of_nonneg_right h.2 h.1⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ _ _ _ a b c h; exact mul_lt_mul_of_pos_left h.2 h.1⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ _ _ _ a b c h; exact mul_lt_mul_of_pos_right h.2 h.1⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ _ _ _ a b c h; exact lt_of_mul_lt_mul_left h.2 h.1⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ _ _ _ a b c h; exact lt_of_mul_lt_mul_right h.2 h.1⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ _ _ _ a b c h; exact le_of_mul_le_mul_left h.2 h.1⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ _ _ _ a b c h; exact le_of_mul_le_mul_right h.2 h.1⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro M _ _ _ _ a b c h; exact le_of_mul_le_mul_left' h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro M _ _ _ _ a b c h; exact lt_of_mul_lt_mul_left' h⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro M _ _ _ _ a b c h; exact le_of_mul_le_mul_right' h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro M _ _ _ _ a b c h; exact lt_of_mul_lt_mul_right' h⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro M _ _ _ _ a b c h; exact lt_of_add_lt_add_left h⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro M _ _ _ _ a b c h; exact lt_of_add_lt_add_right h⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro M _ _ _ a h; exact h.isLeftRegular⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro M _ _ _ a h; exact h.isAddLeftRegular⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro K _ _ _ V _ _ _ _ _ _ c x y h; exact smul_le_smul_of_nonneg_left h.2 h.1⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro K _ _ _ V _ _ _ _ _ _ c x y h; exact smul_lt_smul_of_pos_left h.2 h.1⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro K _ _ _ V _ _ _ _ _ _ c x y h; exact lt_of_smul_lt_smul_left h.2 h.1⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro K _ _ _ V _ _ _ _ _ _ c x y h; exact le_of_smul_le_smul_left h.2 h.1⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro K _ _ _ V _ _ _ _ _ _ c d x h; exact smul_le_smul_of_nonneg_right h.2 h.1⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro K _ _ _ V _ _ _ _ _ _ c d x h; exact smul_lt_smul_of_pos_right h.2 h.1⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro K _ _ _ V _ _ _ _ _ _ c d x h; exact lt_of_smul_lt_smul_right h.2 h.1⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro K _ _ _ V _ _ _ _ _ _ c d x h; exact le_of_smul_le_smul_right h.2 h.1⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro K _ _ _ V _ _ _ _ _ c x h; exact smul_nonneg h.1 h.2⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro K _ _ _ V _ _ _ _ _ c x h; exact smul_pos h.1 h.2⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro R _ _ _ _ x; exact Order.succ_eq_add_one x⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro R _ _ _ _ _ x; exact Order.pred_eq_sub_one x⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro G _ _ _ _ a b p h
  have hc : IsOrderedAddMonoid G ∧ Archimedean G ∧ 0 < p := ⟨inferInstance, inferInstance, h⟩
  simp only [dite_eq_left hc]
  exact (toIcoMod_mem_Ico h a b).1⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro G _ _ _ _ a b p h
  have hc : IsOrderedAddMonoid G ∧ Archimedean G ∧ 0 < p := ⟨inferInstance, inferInstance, h⟩
  simp only [dite_eq_left hc]
  exact (toIocMod_mem_Ioc h a b).2⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro G _ _ _ _ a p h
  have hc : IsOrderedAddMonoid G ∧ Archimedean G ∧ 0 < p := ⟨inferInstance, inferInstance, h⟩
  simp only [dite_eq_left hc, toIcoDiv_apply_left, Int.cast_zero]⟩
theorem proof31 : obligation31 := ⟨True.intro, by
  unfold claim31; intro G _ _ _ _ a p h
  have hc : IsOrderedAddMonoid G ∧ Archimedean G ∧ 0 < p := ⟨inferInstance, inferInstance, h⟩
  simp only [dite_eq_left hc, toIocDiv_apply_right, Int.cast_zero]⟩
theorem proof32 : obligation32 := ⟨True.intro, by
  unfold claim32; intro K _ _ _ V _ _ _ _ _ _ a b c h; exact (le_floorDiv_iff_smul_le h.1).mpr h.2⟩
theorem proof33 : obligation33 := ⟨True.intro, by
  unfold claim33; intro K _ _ _ V _ _ _ _ _ _ a b c h; exact (ceilDiv_le_iff_le_smul h.1).mpr h.2⟩

end GapOrdered3.Proofs
