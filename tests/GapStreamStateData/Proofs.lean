import GapStreamStateData.Article

namespace GapStreamStateData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X g
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X g
  rfl⟩

end GapStreamStateData.Proofs
