import GapDegreewiseSplitRotations.Article

namespace GapDegreewiseSplitRotations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,S,s⟩
  exact (triangleOfDegreewiseSplitRotateRotateIso S s).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,K,L,f⟩
  exact (mappingCone.triangleRotateIsoTriangleOfDegreewiseSplit f).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,⟨h⟩,K,L,f⟩
  exact (mappingCone.trianglehRotateIsoTrianglehOfDegreewiseSplit f).hom_inv_id⟩

end GapDegreewiseSplitRotations.Proofs
