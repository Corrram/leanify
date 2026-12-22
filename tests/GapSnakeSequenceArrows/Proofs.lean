import GapSnakeSequenceArrows.Article

namespace GapSnakeSequenceArrows.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

end GapSnakeSequenceArrows.Proofs
