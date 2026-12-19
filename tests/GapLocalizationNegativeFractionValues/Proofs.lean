import GapLocalizationNegativeFractionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizationNegativeFractionValues.Proofs
open GapLocalizationNegativeFractionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.l
  let := S.a
  let := S.h
  exact Localization.Preadditive.neg'_eq S.W _ S.f rfl⟩

end GapLocalizationNegativeFractionValues.Proofs
