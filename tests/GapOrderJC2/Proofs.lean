import GapOrderJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrderJC2.Proofs
open GapOrderJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X m R _ p q h; subst h; rw [MonomialOrder.sPolynomial_self]; exact MonomialOrder.leadingCoeff_zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ R _ p m h; exact h.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro L _ A B hB C hC x hx; exact (hC x).2 (supClosure_min subset_latticeClosure isSublattice_latticeClosure.1 ((hB x).1 hx))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro L _ A B hB x hx; exact (hB x).2 (subset_infClosure hx)⟩

end GapOrderJC2.Proofs
