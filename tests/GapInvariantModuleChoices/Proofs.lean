import GapInvariantModuleChoices.Article

namespace GapInvariantModuleChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,N⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact (GaloisCoinsertion.setIsotypicComponents R M).u_l_eq x⟩

end GapInvariantModuleChoices.Proofs
