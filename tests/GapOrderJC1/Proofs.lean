import GapOrderJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrderJC1.Proofs
open GapOrderJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X m R _ p h; exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X m R _ p q h; subst h; exact m.leadingCoeff_leadingTerm p⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X m R _ _ p h; exact h.ne_zero, by
  unfold claim2; intro X m R _ _ p h; exact h.coeff_degree⟩

end GapOrderJC1.Proofs
