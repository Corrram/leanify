import GapLocalizationLiftsPreservingZero.Article

namespace GapLocalizationLiftsPreservingZero.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.m
  let := D.n
  let := D.p
  exact congrArg (Sigma.mk D) (Submonoid.LocalizationMap.lift_eq D.f (g := D.g.toMonoidHom) D.hg D.a)⟩

end GapLocalizationLiftsPreservingZero.Proofs
