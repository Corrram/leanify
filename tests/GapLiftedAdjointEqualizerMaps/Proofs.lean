import GapLiftedAdjointEqualizerMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLiftedAdjointEqualizerMaps.Proofs
open GapLiftedAdjointEqualizerMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  let := S.b
  let := S.h
  exact Limits.equalizer.condition (S.V.map (S.F.map (S.e.unit.app S.X))) (LiftRightAdjoint.otherMap S.L S.V S.e S.d S.X)⟩

end GapLiftedAdjointEqualizerMaps.Proofs
