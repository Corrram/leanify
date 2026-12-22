import GapSmallCellAttachmentSquares.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSmallCellAttachmentSquares.Proofs
open GapSmallCellAttachmentSquares Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  let := S.q
  exact (SmallObject.attachCellsιFunctorObjOfSmall.{0} S.f S.p).isPushout.w⟩

end GapSmallCellAttachmentSquares.Proofs
