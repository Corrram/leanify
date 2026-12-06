import GapStructures.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStructures.Proofs
open GapStructures Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro L _ a b; exact inf_le_left⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ x y; exact norm_mul x y⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ x y; exact norm_mul_le x y⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ x; exact norm_neg x⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ A; exact isClosed_closure⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M _ a; exact zero_mul a⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro M _ a; exact mul_one a⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro K _ a ha; exact mul_inv_cancel₀ ha⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro S _ a b c; exact add_assoc a b c⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro S _ a b; exact add_comm a b⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro M _ a b; exact mul_inv_rev a b⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro M _ a; exact neg_neg a⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro B _ a b; exact inf_le_left⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro L _ a b; exact le_sup_left⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro L _ a b; exact inf_le_right⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ a b h; exact le_antisymm h.1 h.2⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro M _ a; exact add_zero a⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro G _ a; exact sub_self a⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro R _ _ _ _ x; exact_mod_cast Int.floor_le_ceil x⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro R _ _ _ _ x; exact Int.fract_nonneg x⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro R _ _ _ _ a; exact mul_one a⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro M _ a b; exact mul_comm a b⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro G _ a b; exact le_total a b⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro M _ _ a; exact zero_add a⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro R _ _ _ _ a; exact star_mul_self_nonneg a⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro M _ _ _ _ a b; exact le_self_add⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro X _ _; infer_instance⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro X _ _; infer_instance⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro X _ _ _ a b; exact isCompact_Icc⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro R _ C _ _ _ x; exact add_zero x⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro R _ A _ _ a; exact mul_one a⟩

end GapStructures.Proofs
