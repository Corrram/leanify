import GapRegularCoinvariantCoordinates.Article

namespace GapRegularCoinvariantCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact (Representation.coinvariantsTprodLeftRegularLEquiv ρ).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,x,z,c⟩
  exact Representation.ofCoinvariantsTprodLeftRegular_mk_tmul_single ρ x z c⟩

end GapRegularCoinvariantCoordinates.Proofs
