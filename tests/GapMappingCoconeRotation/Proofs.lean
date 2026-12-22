import GapMappingCoconeRotation.Article

namespace GapMappingCoconeRotation.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,K,L,f⟩
  exact (mappingCocone.rotateTriangleIso f).hom_inv_id⟩

end GapMappingCoconeRotation.Proofs
