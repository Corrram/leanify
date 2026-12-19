import GapMappingConeHomotopyDescent.Article

namespace GapMappingConeHomotopyDescent.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex CochainComplex.mappingCone

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,M,f,⟨h⟩,x,y,l,r,⟨w⟩,⟨z⟩,n⟩
  exact (mappingCone.descHomotopy f x y l r w z).comm n⟩

end GapMappingConeHomotopyDescent.Proofs
