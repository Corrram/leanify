import GapInvariantFunctionsAndSieveLevels.Article

namespace GapInvariantFunctionsAndSieveLevels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨Γ,k,f,h⟩
  intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s,D,h⟩
  exact ⟨rfl,rfl⟩⟩

end GapInvariantFunctionsAndSieveLevels.Proofs
