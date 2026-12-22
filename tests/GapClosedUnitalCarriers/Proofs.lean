import GapClosedUnitalCarriers.Article

namespace GapClosedUnitalCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.a
  exact congrArg (Sigma.mk D) ((Algebra.gi (R := D.R) (A := D.A)).choice_eq D.U D.h)⟩

end GapClosedUnitalCarriers.Proofs
