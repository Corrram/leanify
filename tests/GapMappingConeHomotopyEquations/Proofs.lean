import GapMappingConeHomotopyEquations.Article

namespace GapMappingConeHomotopyEquations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,K⟩
  exact (mappingCone.homotopyToZeroOfId K).zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,K,L,f⟩
  exact (mappingCone.rotateHomotopyEquivComm₂Homotopy f).zero⟩

end GapMappingConeHomotopyEquations.Proofs
