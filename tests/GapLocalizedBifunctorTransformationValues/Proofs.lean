import GapLocalizedBifunctorTransformationValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizedBifunctorTransformationValues.Proofs
open GapLocalizedBifunctorTransformationValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.c1
  let := S.d1
  let := S.a1
  let := S.b1
  let := S.c2
  let := S.d2
  let := S.a2
  let := S.b2
  let := S.r
  let := S.s
  exact Localization.lift₂NatTrans_app_app S.L1 S.L2 S.W1 S.W2 S.F S.G S.H S.K S.t S.X1 S.X2⟩

end GapLocalizedBifunctorTransformationValues.Proofs
