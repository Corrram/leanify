import GapReflectedArrowFactors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReflectedArrowFactors.Proofs
open GapReflectedArrowFactors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.r
  exact (CategoryTheory.unitCompPartialBijective_symm_apply S.X S.h (CategoryTheory.unitCompPartialBijective S.X S.h S.f)).symm.trans ((CategoryTheory.unitCompPartialBijective S.X S.h).symm_apply_apply S.f)⟩

end GapReflectedArrowFactors.Proofs
