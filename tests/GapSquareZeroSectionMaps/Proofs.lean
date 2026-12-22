import GapSquareZeroSectionMaps.Article

namespace GapSquareZeroSectionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨z⟩,⟨d⟩,m,⟨e⟩⟩
  exact toAlgHom_comp_sectionOfRetractionKerToTensor m e z d⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨z⟩,⟨d⟩,m,⟨e⟩,u,⟨j⟩⟩
  exact toAlgHom_comp_sectionOfRetractionKerToTensorAux m e u j z d⟩

end GapSquareZeroSectionMaps.Proofs
