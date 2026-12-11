import GapCatU8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatU8.Proofs
open GapCatU8 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ K n _ h; exact h ⌊n⌋⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ K n _ h; exact HomologicalComplex.ExactAt.of_isZero h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ K n _ h; exact h.mono _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ _ K n _ h; exact h.epi _⟩

end GapCatU8.Proofs
