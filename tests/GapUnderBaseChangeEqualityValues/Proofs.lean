import GapUnderBaseChangeEqualityValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnderBaseChangeEqualityValues.Proofs
open GapUnderBaseChangeEqualityValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.q
  let := S.a
  let := S.r
  let := S.v
  let := S.i
  exact MorphismProperty.Under.pushoutCongr_hom_app_left_fst S.h S.U⟩

end GapUnderBaseChangeEqualityValues.Proofs
