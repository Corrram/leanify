import GapActions3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapActions3.Proofs
open GapActions3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro S _ x; exact UnitalShelf.one_act x⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ h x y z w u hu v hv s hs t ht; subst hu hv hs ht; exact h.out x y z w⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ _ x y; exact Rack.right_inv x y⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro G _ _ g; exact add_zero g⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro G _ _ g; exact mul_one g⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro G _ S a; exact rfl⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro G _ S a b h; exact h.symm⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro G _ _; have : AddGroup.FG G := inferInstance; simp only [addFreeRankOf, this, ↓reduceDIte, AddCommGroup.freeRank_eq_zero_of_finite, Nat.cast_zero]⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro M _ A h; exact h.isLinearSet⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro M _ A h; exact h.isSemilinearSet⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro M _ A h; exact h.isSemilinearSet⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro M _ A h; exact h.isProperSemilinearSet⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro G _ X _ x _; rfl⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro G _ H K a h; exact DoubleCoset.mem_doubleCoset.2 ⟨1, h.1, 1, h.2, by simp⟩⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro G _ X _ B h; exact h.isInvariantBlock⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro G _ X _ _ x; rfl⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro G _ h; exact ⟨h.isVirtuallyNilpotent⟩⟩

end GapActions3.Proofs
