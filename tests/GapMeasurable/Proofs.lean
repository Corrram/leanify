import GapMeasurable.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMeasurable.Proofs
open GapMeasurable Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _; infer_instance⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ _ _; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ _ _; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro G _ _ _; infer_instance⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ _ _; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ _ _; infer_instance⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ _ A; exact MeasurableSet.of_discrete⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _ _; infer_instance⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ _; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro G _ _ _ _; infer_instance⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro G _ a; exact norm_inv' a⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro G _ a b; exact mul_comm a b⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro E _ x; exact norm_neg x⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro G _ a; exact norm_inv' a⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro R _ x y; exact mul_comm x y⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro R _ x y; exact norm_mul_le x y⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro R _ x y; exact mul_comm x y⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro R _ x y; exact mul_comm x y⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro K _ x y; exact mul_comm x y⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro K _; infer_instance⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro K _; infer_instance⟩

end GapMeasurable.Proofs
