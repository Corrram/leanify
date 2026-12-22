import GapInducedSequenceShiftComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInducedSequenceShiftComponents.Proofs
open GapInducedSequenceShiftComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.a
  let := S.b
  let := S.u
  let := S.v
  let := S.w
  let := S.y
  let := S.z
  exact Functor.ShiftSequence.induced.shiftIso_hom_app_obj S.L S.G S.M S.P S.β S.n S.i S.j S.h S.X⟩

end GapInducedSequenceShiftComponents.Proofs
