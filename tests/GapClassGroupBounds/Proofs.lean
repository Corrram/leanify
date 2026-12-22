import GapClassGroupBounds.Article

namespace GapClassGroupBounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro ⟨R, S, I, r, s, a, i, ⟨d⟩, v, b⟩
  exact Int.cast_pos.mpr (ClassGroup.normBound_pos v b)⟩

end GapClassGroupBounds.Proofs
