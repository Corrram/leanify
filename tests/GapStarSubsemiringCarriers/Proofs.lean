import GapStarSubsemiringCarriers.Article

namespace GapStarSubsemiringCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  let := D.e
  let := D.b
  let := D.g
  exact congrArg (Sigma.mk D) (NonUnitalStarSubsemiring.copy_eq (NonUnitalStarSubsemiring.ofClass D.U) D.S D.h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.r
  let := D.a
  let := D.e
  let := D.b
  let := D.g
  exact congrArg (Sigma.mk D) (StarSubsemiring.copy_eq (StarSubsemiring.ofClass D.U) D.S D.h)⟩

end GapStarSubsemiringCarriers.Proofs
