import GapRestrictedSliceTransposeRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedSliceTransposeRecovery.Proofs
open GapRestrictedSliceTransposeRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.q
  let := S.p
  let := S.r
  let := S.h
  let := S.k
  let := S.u
  exact ((MorphismProperty.Over.mapPullbackAdj S.P S.Q S.f S.a S.b).homEquiv S.A S.B).symm_apply_apply _⟩

end GapRestrictedSliceTransposeRecovery.Proofs
