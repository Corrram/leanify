import GapAdditiveMonoidBialgebras.Article

namespace GapAdditiveMonoidBialgebras.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,H,k,⟨h⟩,x⟩
  exact (AddMonoidAlgebra.mapDomainBialgHomEquiv (R := R) (G := G) (H := H)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,x⟩
  exact (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R G).symm_apply_apply x⟩

end GapAdditiveMonoidBialgebras.Proofs
