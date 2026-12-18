import GapSelfHomotopyData.Article

namespace GapSelfHomotopyData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ H
  exact funext H.2.2.map_zero_left⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ e
  rfl⟩

end GapSelfHomotopyData.Proofs
