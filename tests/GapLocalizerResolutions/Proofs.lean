import GapLocalizerResolutions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizerResolutions.Proofs
open GapLocalizerResolutions Leanify.Types CategoryTheory

theorem leftTriangle {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (P : JFPDnLeftHomOf C D) : JFPDnLeftTriangleOf P := P.2.2.2.2.comm
theorem rightTriangle {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (P : JFPDnRightHomOf C D) : JFPDnRightTriangleOf P := P.2.2.2.2.comm
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply leftTriangle⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply rightTriangle⟩

end GapLocalizerResolutions.Proofs
