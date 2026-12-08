import GapCoveredTypes1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredTypes1.Proofs
open GapCoveredTypes1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ V _ _ A _ p v w; exact add_vadd v w p⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M _ _ _ a b c h; exact add_le_add_right h a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ R _ _ r; exact add_zero r⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ V _ _ A _ p q v hv; subst hv; exact vsub_vadd p q⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro M _ _ _ a b c h; exact add_le_add_left h a⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M _ _ _ _ a b h; exact exists_add_of_le h⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro M _ _ _ a b c h; exact add_lt_add_right h a⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro M _ _ _ a b c h; exact add_lt_add_left h a⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro M _ _ _ a b c h; exact mul_lt_mul_right h a⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro M _ _ _ a b c h; exact le_of_add_le_add_left h⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro M _ _ _ a b c h; exact mul_lt_mul_left h a⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ _ _ _ a h; exact h.2⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro M _ _ _ a b c h; exact le_of_add_le_add_right h⟩

theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro M _ a b h; exact h.comm b⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro M _ _ _ _ a b h; exact exists_mul_of_le h⟩

end GapCoveredTypes1.Proofs
