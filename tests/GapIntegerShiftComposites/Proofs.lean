import GapIntegerShiftComposites.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIntegerShiftComposites.Proofs
open GapIntegerShiftComposites Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  let _ := A.a
  let _ := A.b
  let _ := A.c
  let _ := A.h
  let _ := A.p
  let _ := A.q
  let _ := A.r
  let _ := A.u
  let _ := A.v
  exact (inferInstance : CategoryTheory.NatTrans.CommShift₂Int (A.f ≫ A.g))⟩

end GapIntegerShiftComposites.Proofs
