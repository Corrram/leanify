import GapLiftedAdjointCoequalizerMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLiftedAdjointCoequalizerMaps.Proofs
open GapLiftedAdjointCoequalizerMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.b
  let := S.d
  let := S.h
  exact Limits.coequalizer.condition (S.L.map (S.U.map (S.u.counit.app S.Y))) (LiftLeftAdjoint.otherMap S.R S.L S.u S.v S.Y)⟩

end GapLiftedAdjointCoequalizerMaps.Proofs
