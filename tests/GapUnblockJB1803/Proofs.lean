import GapUnblockJB1803.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1803.Proofs
open GapUnblockJB1803 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (AlgebraicGeometry.LocallyRingedSpace.coequalizerCoforkIsColimit z.f z.g).fac _ CategoryTheory.Limits.WalkingParallelPair.one⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z f g h
  exact (AlgebraicGeometry.LocallyRingedSpace.coequalizerCoforkIsColimit z.f z.g).hom_ext h⟩

end GapUnblockJB1803.Proofs
