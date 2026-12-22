import GapInducedShiftAdditionComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInducedShiftAdditionComponents.Proofs
open GapInducedShiftAdditionComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  let := S.g
  let := S.h
  let := S.o
  let := S.p
  exact HasShift.Induced.add_hom_app_obj S.F S.s S.e S.x S.y S.X⟩

end GapInducedShiftAdditionComponents.Proofs
