import GapClasses.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapClasses.Proofs
open GapClasses Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro M _ a; exact mul_zero a⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ a ha; exact mul_inv_cancel₀ ha⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ a b; exact mul_comm a b⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro G _ a ha; exact inv_mul_cancel₀ ha⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro M _ a; exact zero_mul a⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ a b c; exact mul_add a b c⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ a b c; exact mul_assoc a b c⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ a; exact one_mul a⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ a b c; exact mul_sub a b c⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ a b c; exact mul_assoc a b c⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ a; exact mul_one a⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _ a; exact bot_le⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ _ a; exact le_top⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ _; exact bot_le⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ _ a; exact bot_le⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ a b; exact le_total a b⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ _ a b; exact Set.finite_Icc a b⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ _ _ a; exact isOpen_gt' a⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ _ _ a; exact isOpen_lt' a⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ A; exact isClosed_closure⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro X _ x; exact dist_self x⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro X _ x y; exact dist_comm x y⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro E _ x y; exact norm_add_le x y⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro E _ x; exact norm_neg x⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro R _ x y; exact norm_mul_le x y⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro M _ a; exact one_mul a⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro M _ a; exact add_zero a⟩

end GapClasses.Proofs
