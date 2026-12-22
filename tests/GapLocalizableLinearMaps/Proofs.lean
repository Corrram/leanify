import GapLocalizableLinearMaps.Article

namespace GapLocalizableLinearMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.n
  let := D.a
  let := D.b
  let := D.p
  exact congrArg (Sigma.mk D) (Module.FinitePresentation.linearEquivMap_apply D.S D.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.r
  let := D.m
  let := D.n
  let := D.a
  let := D.b
  let := D.p
  exact congrArg (Sigma.mk D) (Module.FinitePresentation.linearEquivMapExtendScalars_apply D.S D.f)⟩

end GapLocalizableLinearMaps.Proofs
