import GapClosedFunctorComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapClosedFunctorComparisons.Proofs
open GapClosedFunctorComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  let := S.a
  let := S.b
  let := S.u
  let := S.v
  let := S.p
  exact (show CategoryTheory.MonoidalClosedFunctor S.F from h).comparison_iso⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S h
  let := S.a
  let := S.b
  let := S.u
  let := S.v
  let := S.p
  intro X Y
  let := h X
  exact CategoryTheory.NatIso.isIso_app_of_isIso (CategoryTheory.expComparison S.F X).natTrans Y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S h
  let := S.a
  let := S.b
  let := S.u
  let := S.v
  let := S.p
  constructor
  intro X
  let := h X
  exact CategoryTheory.NatIso.isIso_of_isIso_app _⟩

end GapClosedFunctorComparisons.Proofs
