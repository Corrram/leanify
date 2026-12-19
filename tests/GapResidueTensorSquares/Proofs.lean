import GapResidueTensorSquares.Article

namespace GapResidueTensorSquares.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,Z,f,g,T⟩
  exact T.isPullback_SpecMap_tensor⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,Z,f,g,x⟩
  exact Scheme.Pullback.ofPointTensor_SpecTensorTo x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,Z,f,g,x,y,h⟩
  rfl⟩

end GapResidueTensorSquares.Proofs
