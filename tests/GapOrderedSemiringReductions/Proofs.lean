import GapOrderedSemiringReductions.Article

namespace GapOrderedSemiringReductions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ _ _ Y _ _ _ g
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ _ _ Y _ _ _ g
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ _ _ Y _ _ _ g
  rfl⟩

end GapOrderedSemiringReductions.Proofs
