import GapIterationArrowComposites.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIterationArrowComposites.Proofs
open GapIterationArrowComposites Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.l
  let := S.s
  let := S.b
  let := S.w
  let := S.h
  exact CategoryTheory.SmallObject.SuccStruct.Iteration.mapObj_trans S.A S.B S.D S.f S.g le_rfl le_rfl le_rfl S.f S.g⟩

end GapIterationArrowComposites.Proofs
