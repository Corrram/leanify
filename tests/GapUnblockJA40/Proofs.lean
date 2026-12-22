import GapUnblockJA40.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA40.Proofs
open GapUnblockJA40 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro A _ _ _ a b _ _ ⟨rfl, rfl⟩; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro A _ _ _ _ _ x y ⟨rfl, rfl, h⟩; exact congrArg MaxTropical.trop (max_eq_right h)⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; exact ⟨⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩, by
  unfold claim2; intro A _ _ _ x y; exact MaxTropical.add_pow x y _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro A _ _ _ a b _ _ ⟨rfl, rfl⟩; rfl⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro A _ _ _ _ _ x y ⟨rfl, rfl, h⟩; exact congrArg MinTropical.trop (min_eq_left h)⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; exact ⟨⟨2, by norm_num⟩, ⟨2, by norm_num⟩, ⟨2, by norm_num⟩⟩, by
  unfold claim5; intro A _ _ _ x y; exact MinTropical.add_pow x y _⟩

end GapUnblockJA40.Proofs
