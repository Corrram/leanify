import GapLowerJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapLowerJC2.Proofs
open GapLowerJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X I _ x i w f hf h; subst h; rw [hf]; exact congrFun (Combinatorics.Line.diagonal_apply x) i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X m R _ p q r x a ha b hb h; obtain ⟨rfl, rfl⟩ := h; subst ha; subst hb; rw [← map_add]; exact congrArg _ (by rw [MonomialOrder.subLTerm, MonomialOrder.leadingTerm, add_sub_cancel])⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X m R _ s t a b h; exact h, by
  unfold claim2; intro X m R _ p q r x h; obtain ⟨h1, h2, h3, h4⟩ := h; rw [dite_eq_left h1] at h2; subst h2; rw [MonomialOrder.reduce, map_sub, map_mul, h3, h4, mul_zero, sub_zero]⟩

end GapLowerJC2.Proofs
