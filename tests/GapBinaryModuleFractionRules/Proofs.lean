import GapBinaryModuleFractionRules.Article

namespace GapBinaryModuleFractionRules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.a
  exact congrArg (Sigma.mk D) (LocalizedModule.liftOn₂_mk D.f D.h D.p.1 D.q.1 D.p.2 D.q.2)⟩

end GapBinaryModuleFractionRules.Proofs
