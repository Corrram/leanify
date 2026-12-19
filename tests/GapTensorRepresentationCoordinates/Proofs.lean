import GapTensorRepresentationCoordinates.Article

namespace GapTensorRepresentationCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,I,d,x⟩
  exact ((Representation.finsuppTensorLeft ρ σ I).toLinearEquiv).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,I,d,x⟩
  exact ((Representation.finsuppTensorRight ρ σ I).toLinearEquiv).apply_symm_apply x⟩

end GapTensorRepresentationCoordinates.Proofs
