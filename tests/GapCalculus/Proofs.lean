import GapCalculus.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCalculus.Proofs
open GapCalculus Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ E _ _ F _ _ f A x h; exact h.differentiableWithinAt⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ E _ _ F _ _ f x h; exact h.differentiableAt⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ E _ _ F _ _ f h A; exact h.differentiableOn⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ E _ _ F _ _ f A x h; exact h.analyticWithinAt⟩

end GapCalculus.Proofs
