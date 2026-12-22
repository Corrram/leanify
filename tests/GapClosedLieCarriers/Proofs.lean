import GapClosedLieCarriers.Article

namespace GapClosedLieCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.l
  let := D.a
  exact congrArg (Sigma.mk D) ((LieSubalgebra.gi D.R D.L).choice_eq D.U D.h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.r
  let := D.l
  let := D.m
  let := D.a
  let := D.b
  exact congrArg (Sigma.mk D) ((LieSubmodule.gi D.R D.L D.M).choice_eq D.U D.h)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  let := D.r
  let := D.m
  let := D.a
  let := D.b
  let := D.c
  exact congrArg (Sigma.mk D) ((NonUnitalAlgebra.gi (R := D.R) (A := D.A)).choice_eq D.U D.h)⟩

end GapClosedLieCarriers.Proofs
