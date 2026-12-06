import GapModules3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapModules3.Proofs
open GapModules3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ M _ _ _ x; exact add_zero x⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ M _ _ h; exact Module.Baer.injective h.out⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ S _ _ _ a b; exact mul_comm a b⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ L _ _ _; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ _ A _ _ _ _ a; exact add_zero a⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ _ L _ _ _ _ _ a; exact add_zero a⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ S _ _ _; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro K _ L _ _ _; infer_instance⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro K _ L _ _ _; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro K _ L _ _ _; infer_instance⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ S _ _ _; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ A _ _ _ a; exact mul_one a⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ _ A _ _ _ _ _ a; exact add_zero a⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro R _ L _ _ _; exact ⟨LieAlgebra.isEngelian_of_isNoetherian⟩⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro K _ L _ _; exact Nat.cast_nonneg _⟩

theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro R _ M _ _ S _ _ h; exact ⟨h.isIsotypic⟩⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro K _ L _ _ _; simp only [pinsExponentOf]; split_ifs; positivity⟩

theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro K _ L _ _ _ a; split_ifs; positivity⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro R _ S _ _ _; simp only [stdSmoothRelDimOf]; split_ifs; positivity⟩

theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro V _ _ x y h; exact h.symm⟩
end GapModules3.Proofs
