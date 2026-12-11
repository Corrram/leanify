import GapModules.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapModules.Proofs
open GapModules Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ M _ _ _; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ M _ _ _ x; exact add_zero x⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ M _ _ _; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ M _ _ _ x; exact zero_add x⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ M _ _ _ x; exact sub_self x⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ _; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ _; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ _ a; exact mul_one a⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ _ a; exact one_mul a⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ _ a; exact mul_one a⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ _; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ _ a; exact add_zero a⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ _ a; exact one_mul a⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ _; infer_instance⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro R _ _ a; exact mul_zero a⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro K _ _ a; exact mul_one a⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro K _ _ _ a; exact add_zero a⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro K _ _ _ a b; exact mul_comm a b⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro R _ _; infer_instance⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro K _ V _ _ A; exact Nat.cast_nonneg _⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro M _ N _ f x y; rfl⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro R _ I _ _ A; exact Matrix.permanent_transpose A⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro R _ f g; simp only [Polynomial.wronskian]; ring⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro R _ f a; simp [Polynomial.natDegree_scaleRoots]⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro R _ f; simp⟩

end GapModules.Proofs
