import GapConcreteArrowRangeFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConcreteArrowRangeFactorizations.Proofs
open GapConcreteArrowRangeFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  let := S.c
  let := S.a
  let := S.b
  let := S.p
  exact (ConcreteCategory.functorialSurjectiveInjectiveFactorizationData C).fac_app (f := S.f)⟩

end GapConcreteArrowRangeFactorizations.Proofs
