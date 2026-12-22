import GapCospanTransforms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCospanTransforms.Proofs
open GapCospanTransforms Leanify.Types CategoryTheory

theorem leftSquareExists {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (P : JFHDCospanOf C D) : JFHDLeftSquareOf P :=
  ⟨P.2.2.2.2.2.2.2.2.squareLeft.iso⟩
theorem rightSquareExists {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (P : JFHDCospanOf C D) : JFHDRightSquareOf P :=
  ⟨P.2.2.2.2.2.2.2.2.squareRight.iso⟩
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply leftSquareExists⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply rightSquareExists⟩

end GapCospanTransforms.Proofs
