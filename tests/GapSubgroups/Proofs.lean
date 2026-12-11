import GapSubgroups.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSubgroups.Proofs
open GapSubgroups Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ _ g; exact mul_one g⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ h g; unfold orderOfElt; exact_mod_cast (h.out g).orderOf_pos⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ h g; exact h.out g⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro G _ h; exact ⟨h.isVirtuallyNilpotent⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro G _ _ g; exact mul_one g⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro G _ _ g; exact add_zero g⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro G _ _ g; exact add_zero g⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro G _ _ g; exact IsAddKleinFour.add_self g⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro G _ _; exact ⟨Monoid.ExponentExists.of_finite⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro G _ _; exact ⟨AddMonoid.ExponentExists.of_finite⟩⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro G _ X _ _ x; rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro G _ X _ B h; exact h.isInvariantBlock⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro G _ X _ B h; exact h.isBlock⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro M _ a h n b hb; exact h.dvd⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro G _ S T h; exact h.nonempty_left⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro G _ S T h; exact h.nonempty_right⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro M _ A hA B hB; exact hA.union hB⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro G _ S a; rfl⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro G _ S a b h; exact h.symm⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro G _ _; have : Nonempty G := ⟨1⟩; show ((commProb G : ℚ) : ℝ) = 1; rw [commProb_eq_one_iff.mpr inferInstance]; simp⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro G _ _; have : Nonempty G := ⟨1⟩; exact_mod_cast commProb_pos G⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro G _ _; have : Group.FG G := inferInstance; simp only [freeRankOf, this, ↓reduceDIte, CommGroup.freeRank_eq_zero_of_finite, Nat.cast_zero]⟩

end GapSubgroups.Proofs
