import GapStarGenerationFixedSets.Article

namespace GapStarGenerationFixedSets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.s
  let := D.a
  let := D.b
  let := D.g
  let := D.m
  exact congrArg (Sigma.mk D) (NonUnitalStarAlgebra.gi.choice_eq D.S D.h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.r
  let := D.s
  let := D.a
  let := D.b
  let := D.g
  let := D.m
  exact congrArg (Sigma.mk D) (StarAlgebra.gi.choice_eq D.S D.h)⟩

end GapStarGenerationFixedSets.Proofs
