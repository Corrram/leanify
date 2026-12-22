import GapCyclotomicGroupCoordinates.Article

namespace GapCyclotomicGroupCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,m,⟨u⟩,⟨c⟩,⟨h⟩,x⟩
  exact (galCyclotomicEquivUnitsZMod (L := S) h).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,m,⟨u⟩,⟨c⟩,⟨h⟩,x⟩
  exact (galXPowEquivUnitsZMod (L := S) h).apply_symm_apply x⟩

end GapCyclotomicGroupCoordinates.Proofs
