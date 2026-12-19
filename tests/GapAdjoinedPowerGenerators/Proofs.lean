import GapAdjoinedPowerGenerators.Article

namespace GapAdjoinedPowerGenerators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,x,⟨h⟩⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,x,⟨h⟩,⟨k⟩⟩
  rfl⟩

end GapAdjoinedPowerGenerators.Proofs
