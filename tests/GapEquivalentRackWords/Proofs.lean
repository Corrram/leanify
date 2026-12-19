import GapEquivalentRackWords.Article

namespace GapEquivalentRackWords.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.g
  obtain ⟨h⟩ := D.h
  exact congrArg (Sigma.mk D) (Rack.toEnvelGroup.mapAux.well_def D.f h)⟩

end GapEquivalentRackWords.Proofs
