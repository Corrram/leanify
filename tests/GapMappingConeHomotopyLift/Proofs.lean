import GapMappingConeHomotopyLift.Article

namespace GapMappingConeHomotopyLift.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex CochainComplex.mappingCone

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,M,f,⟨h⟩,x,y,l,r,⟨w⟩,⟨z⟩,n⟩
  exact (mappingCone.liftHomotopy f x y l r w z).comm n⟩

end GapMappingConeHomotopyLift.Proofs
