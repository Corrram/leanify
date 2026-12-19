import GapHopfGroupUnitMaps.Article

namespace GapHopfGroupUnitMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,A,s,b,x,y⟩
  exact map_mul (GroupLike.toUnits R) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,A,s,b,x,y⟩
  exact map_add (Bialgebra.counitBialgHom R A) x y⟩

end GapHopfGroupUnitMaps.Proofs
