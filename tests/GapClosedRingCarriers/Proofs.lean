import GapClosedRingCarriers.Article

namespace GapClosedRingCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.m
  exact congrArg (Sigma.mk D) ((Subring.gi D.R).choice_eq D.U D.h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.m
  exact congrArg (Sigma.mk D) ((Subsemiring.gi D.R).choice_eq D.U D.h)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  let := D.m
  exact congrArg (Sigma.mk D) ((Subfield.gi D.R).choice_eq D.U D.h)⟩

end GapClosedRingCarriers.Proofs
