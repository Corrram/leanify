import GapSearchPositionData.Article

namespace GapSearchPositionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro x y rfl
  exact Nat.cast_zero⟩

end GapSearchPositionData.Proofs
