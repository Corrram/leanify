import GapDerivedFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDerivedFactorizations.Proofs
open GapDerivedFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.loc
  let := S.der
  exact CategoryTheory.Functor.leftDerived_fac S.R S.α S.W S.G S.β⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  let := S.loc
  let := S.der
  exact CategoryTheory.Functor.rightDerived_fac S.R S.α S.W S.G S.β⟩

end GapDerivedFactorizations.Proofs
