import GapEndpointHomotopyValues.Article

namespace GapEndpointHomotopyValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [HomologicalComplex.cylinder.ι₀_desc, HomologicalComplex.pathObject.lift_π₀]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [HomologicalComplex.cylinder.ι₁_desc, HomologicalComplex.pathObject.lift_π₁]⟩

end GapEndpointHomotopyValues.Proofs
