import GapEnlargingModuleDenominators.Article

namespace GapEnlargingModuleDenominators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.a
  exact congrArg (Sigma.mk D) (IsLocalizedModule.liftOfLE_apply D.S D.T D.h (LocalizedModule.mkLinearMap D.S D.M) (LocalizedModule.mkLinearMap D.T D.M) D.x)⟩

end GapEnlargingModuleDenominators.Proofs
