import GapLowerJC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapLowerJC3.Proofs
open GapLowerJC3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ R _ p q m h; obtain ⟨rfl, rfl⟩ := h; exact Nat.cast_le.2 (MvPolynomial.degLex_totalDegree_monotone (MonomialOrder.degree_sub_LTerm_le p))⟩

end GapLowerJC3.Proofs
