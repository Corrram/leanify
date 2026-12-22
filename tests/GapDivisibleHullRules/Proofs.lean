import GapDivisibleHullRules.Article

namespace GapDivisibleHullRules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.a
  exact congrArg (Sigma.mk D) (DivisibleHull.liftOn_mk D.m D.s D.f D.h)⟩

end GapDivisibleHullRules.Proofs
