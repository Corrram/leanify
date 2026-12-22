import GapHomogeneousIdealReconstructions.Article

namespace GapHomogeneousIdealReconstructions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,G,g,I⟩
  apply HomogeneousIdeal.ext
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,G,g,I⟩
  apply HomogeneousIdeal.ext
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,G,g,I⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,a,G,g,I⟩
  exact Subsemiring.toSubsemiring_homogeneousCore_le G I⟩

end GapHomogeneousIdealReconstructions.Proofs
