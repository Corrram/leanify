import GapCoinvariantTensorCoordinates.Article

namespace GapCoinvariantTensorCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,B,z,x,y⟩
  exact map_add (Rep.coinvariantsTensorMk A B z) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,I,d,x⟩
  exact (Rep.coinvariantsTensorFreeLEquiv A I).apply_symm_apply x⟩

end GapCoinvariantTensorCoordinates.Proofs
