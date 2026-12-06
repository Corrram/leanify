import GapGroups.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGroups.Proofs
open GapGroups Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ _ g; exact mul_one g⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ _ g; exact one_mul g⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ _ g; exact mul_inv_cancel g⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro G _ _ g; exact sub_self g⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro G _ _; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro G _ _; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro G _ _ g; exact add_zero g⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro M _ _ a; exact mul_one a⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro M _ _ a; exact add_zero a⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro G _; exact Nat.cast_nonneg _⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro G _; exact Nat.cast_nonneg _⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro G _; exact Nat.cast_nonneg _⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro G _; exact Nat.cast_nonneg _⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro G _ g; exact Nat.cast_nonneg _⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro G _ g h; subst h; exact IsOfFinAddOrder.zero⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro M _ a b; exact Nat.cast_nonneg _⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro M _ a b h; exact h.not_isUnit⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro G _; exact one_mem_commutatorSet G⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro G _ g; exact ⟨g, -g, by simp [addCommutatorElement_def]⟩⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro M _ a h; exact h⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro G _ X _ B hB x; rfl⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro G _ X _ x g h; exact h g⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro G _ X _ _ x; rfl⟩

end GapGroups.Proofs
