import GapJoinsBySaturation.Article

namespace GapJoinsBySaturation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ d
  rfl⟩

end GapJoinsBySaturation.Proofs
