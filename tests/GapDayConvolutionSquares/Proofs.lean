import GapDayConvolutionSquares.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDayConvolutionSquares.Proofs
open GapDayConvolutionSquares Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m A
  let _ := A.mono
  let _ := A.src
  let _ := A.tgt
  exact CategoryTheory.MonoidalCategory.DayConvolution.unit_app_map_app A.f A.g A.x A.y⟩

end GapDayConvolutionSquares.Proofs
