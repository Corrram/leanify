import GapWeightedLimitChanges.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWeightedLimitChanges.Proofs
open GapWeightedLimitChanges Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.a
  let _ := S.b
  exact CategoryTheory.Functor.weightedLimObjObjMap_π S.g S.F S.x⟩

end GapWeightedLimitChanges.Proofs
