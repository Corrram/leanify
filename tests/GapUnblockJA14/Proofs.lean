import GapUnblockJA14.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA14.Proofs
open GapUnblockJA14 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro A _ X x c f rfl; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro A _ X x y c d f ⟨rfl, rfl⟩; simp⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X x c h; exact_mod_cast (FreeAbelianGroup.mem_support_iff x c).1 h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro A _ X x y c d f ⟨rfl, rfl⟩; simp⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X Y g x c rfl; simp⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X R _ f x y p q ⟨rfl, rfl⟩; simp⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro X A _ x a p ⟨h, rfl⟩; exact FreeCommRing.isSupported_of.2 h⟩

end GapUnblockJA14.Proofs
