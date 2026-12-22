import GapNonunitalStarCarriers.Article

namespace GapNonunitalStarCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  let := D.m
  let := D.s
  exact congrArg (Sigma.mk D) (congrArg NonUnitalStarSubalgebra.toNonUnitalSubring (NonUnitalStarSubalgebra.copy_eq D.U D.S D.h))⟩

end GapNonunitalStarCarriers.Proofs
