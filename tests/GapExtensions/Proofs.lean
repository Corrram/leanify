import GapExtensions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapExtensions.Proofs
open GapExtensions Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ L _ _ _; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ L _ _ _; infer_instance⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ L _ _ _ _; exact ⟨⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ L _ _ _ _; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ A _ _ _ x; exact Algebra.IsIntegral.isIntegral x⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ L _ _ _ x; exact Algebra.IsSeparable.isSeparable K x⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro K _ L _ _ _; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ A _ _ _; infer_instance⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro K _ L _ _ h; exact h.isIntegral⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ A _ _ _; infer_instance⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ A _ _ h; exact h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ A _ _ _; infer_instance⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ A _ _ _; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ A _ _ _; infer_instance⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ A _ _ _; infer_instance⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro R _ A _ _ _; infer_instance⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ A _ _ _; infer_instance⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro R _ A _ _ _; infer_instance⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro R _ A _ _ _; infer_instance⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro R _ A _ _ _ a; exact mul_one a⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro R _ A _ _ _ a; exact add_zero a⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro R _ _ K _ _ _ x; exact mul_one x⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro R _ _ K _ _ _ x y; exact mul_comm x y⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro K _ L _ _ _ _; exact IsAlgClosure.isAlgClosed (R := K)⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro K _ L _ _ _; exact IsSepClosure.sep_closed (k := K)⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro K _ L _ _; exact Nat.cast_nonneg _⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro K _ L _ _; exact Nat.cast_nonneg _⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro R _ A _ _ a; exact mul_one a⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro R _ C _ _ _ _ x; exact add_zero x⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro R _ C _ _ _ a h; exact add_zero a⟩

end GapExtensions.Proofs
