import GapDayUnitComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDayUnitComponents.Proofs
open GapDayUnitComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h A
  let _ := A.m
  let _ := A.unit
  let _ := A.conv
  let _ := A.pres
  exact ((CategoryTheory.MonoidalCategory.DayConvolutionUnit.leftUnitor A.U A.F).app A.X).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h A
  let _ := A.m
  let _ := A.unit
  let _ := A.conv
  let _ := A.pres
  exact ((CategoryTheory.MonoidalCategory.DayConvolutionUnit.rightUnitor A.U A.F).app A.X).isIso_hom⟩

end GapDayUnitComponents.Proofs
