import GapMonoids.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonoids.Proofs
open GapMonoids Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro M _ a b; exact mul_comm a b⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M _ a b; exact add_comm a b⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ a b; exact mul_inv a b⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro M _ a b; exact neg_add' a b⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro S _ a b c h; exact mul_left_cancel h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro S _ a b c h; exact mul_right_cancel h⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro S _ a b c h; exact add_left_cancel h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro S _ a b c h; exact add_right_cancel h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro M _ a b c h; exact add_left_cancel h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro M _ a b c h; exact add_right_cancel h⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro S _ a; exact mul_zero a⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro M _ _ a ha b c h; exact mul_left_cancel₀ ha h⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro M _ _ a ha b c h; exact mul_right_cancel₀ ha h⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro M _ _ a ha b c h; exact mul_left_cancel₀ ha h⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro M _ _ a ha b c h; exact mul_right_cancel₀ ha h⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro M _ _ a b; exact IsMulCommutative.is_comm.comm a b⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro M _ _ a b; exact IsAddCommutative.is_comm.comm a b⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro M _ _ a; exact add_zero a⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro G _ _ a b; exact add_comm a b⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro G _ _ a; exact sub_self a⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro S _ _ a b c h; exact add_left_cancel h⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro S _ _ a b c h; exact add_left_cancel h⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro S _ _ a b c h; exact add_right_cancel h⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro M _ _ _ _ a b; exact le_self_mul⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro M _ _ _ a b c h; exact le_of_mul_le_mul_left' h⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro M _ a b; exact le_total a b⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro G _ a b; exact add_comm a b⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro G _ _ a; exact mul_one a⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro G _ _ a; exact add_zero a⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro G _ _ a; exact one_mul a⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro G _ _ a; exact zero_add a⟩

end GapMonoids.Proofs
