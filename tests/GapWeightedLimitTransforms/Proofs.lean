import GapWeightedLimitTransforms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWeightedLimitTransforms.Proofs
open GapWeightedLimitTransforms Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  let _ := A.h
  exact inferInstanceAs (CategoryTheory.IsIso ((A.W.weightedLimObj (C := C)).map A.a))⟩

end GapWeightedLimitTransforms.Proofs
