import GapTapeTransitionData.Article

namespace GapTapeTransitionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro e i c ⟨rfl,rfl⟩
  rfl⟩

end GapTapeTransitionData.Proofs
