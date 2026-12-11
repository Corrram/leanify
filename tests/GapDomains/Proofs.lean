import GapDomains.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDomains.Proofs
open GapDomains Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ a; classical exact EuclideanDomain.gcd_zero_right a⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ a; classical exact EuclideanDomain.lcm_zero_right a⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ a ha; exact EuclideanDomain.div_self ha⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ a; exact EuclideanDomain.mod_self a⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro M _ _ a; exact normalize_idem a⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ a; exact neg_neg a⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ a; exact inv_inv a⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro M _ _ a b; exact neg_mul a b⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro M _ _ a b; exact gcd_comm a b⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro M _ _ a; exact mul_one a⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro M _ _ a; exact mul_one a⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro M _ a b c h; exact mul_left_cancel h⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro M _ a b c h; exact mul_right_cancel h⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro M _ a b c h; exact mul_left_cancel h⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro M _ a b c h; exact add_right_cancel h⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro M _ a b c h; exact add_left_cancel h⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro M _ _ a b h; exact mul_eq_one_symm h⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro M _ _ a b h; exact add_eq_zero_symm h⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro M _ _ _ _ a; exact mul_one a⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro R _ _ a; exact add_zero a⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro R _ _ a; exact add_zero a⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro L _ M _ _ _ x; exact add_zero x⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro L _ M _ _ _ x; exact add_zero x⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro G _ X _ _ x; rfl⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro G _ X _ _ x; rfl⟩

end GapDomains.Proofs
