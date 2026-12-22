import GapEnrichedRightUnitValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEnrichedRightUnitValues.Proofs
open GapEnrichedRightUnitValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.m
  let := S.d
  let := S.e
  change 𝟙 (S.F.forget.obj S.X) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp⟩

end GapEnrichedRightUnitValues.Proofs
