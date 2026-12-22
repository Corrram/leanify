import GapEnrichedLeftUnitValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEnrichedLeftUnitValues.Proofs
open GapEnrichedLeftUnitValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.m
  let := S.d
  let := S.e
  change 𝟙 (S.F.forget.obj S.X) ≫ S.F.forget.map (𝟙 S.X) ≫ 𝟙 _ = _
  simp⟩

end GapEnrichedLeftUnitValues.Proofs
