import GapGrothendieckFiberRestrictionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGrothendieckFiberRestrictionValues.Proofs
open GapGrothendieckFiberRestrictionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  exact (Grothendieck.ιCompFunctorFrom (F := S.F) S.fib S.h S.u S.v S.X).hom_inv_id⟩

end GapGrothendieckFiberRestrictionValues.Proofs
