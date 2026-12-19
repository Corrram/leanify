import GapStrongCocartesianFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStrongCocartesianFactorizations.Proofs
open GapStrongCocartesianFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.strong
  let _ := S.lift
  exact CategoryTheory.Functor.IsStronglyCocartesian.fac S.p S.f S.u S.h S.v⟩

end GapStrongCocartesianFactorizations.Proofs
