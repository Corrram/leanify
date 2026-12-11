import GapIntervals.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIntervals.Proofs
open GapIntervals Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ a b h; exact Set.left_mem_Icc.mpr h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ a b h; exact Set.right_mem_Ioc.mpr h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ a b h; exact Set.left_mem_Ico.mpr h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ a b c h; exact h.1⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ a; exact le_refl a⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ a b h; exact h⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ a; exact le_refl a⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ a b h; exact h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ _ a b; exact Set.finite_Icc a b⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ _ _ a; exact isClosed_Ici⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ _ _ a; exact isClosed_Iic⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ a b s h; exact h.1⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ a b s h; exact Set.Ioc_subset_Icc_self h⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ a s h; exact le_of_lt h⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ a b h hab; exact h (le_of_eq hab)⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ _ _ a; exact isOpen_lt' a⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ _ _ a; exact isOpen_gt' a⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro x h; exact h⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro x h; exact h⟩

end GapIntervals.Proofs
