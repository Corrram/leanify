import GapRightUniversalDiagramIsoValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRightUniversalDiagramIsoValues.Proofs
open GapRightUniversalDiagramIsoValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.ch
  exact (Functor.RightExtension.isUniversalEquivOfIso₂ S.A S.B S.i S.j S.w).symm_apply_apply _⟩

end GapRightUniversalDiagramIsoValues.Proofs
