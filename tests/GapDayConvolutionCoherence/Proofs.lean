import GapDayConvolutionCoherence.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDayConvolutionCoherence.Proofs
open GapDayConvolutionCoherence Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h A
  let _ := A.m
  let _ := A.fg
  let _ := A.gh
  let _ := A.fgh
  let _ := A.abc
  let _ := A.left
  let _ := A.right
  exact ((CategoryTheory.MonoidalCategory.DayConvolution.associator A.F A.G A.H).app A.X).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h A
  let _ := A.m
  let _ := A.fg
  let _ := A.gf
  let _ := A.bc
  let _ := A.bd
  exact ((CategoryTheory.MonoidalCategory.DayConvolution.braiding A.F A.G).app A.X).isIso_hom⟩

end GapDayConvolutionCoherence.Proofs
