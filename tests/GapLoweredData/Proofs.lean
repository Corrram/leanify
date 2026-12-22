import GapLoweredData.Article

namespace GapLoweredData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ x c rfl
  exact ULower.up_down⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ c x rfl
  exact ULower.down_up⟩

end GapLoweredData.Proofs
