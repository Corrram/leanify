import GapTapeStateData.Article

namespace GapTapeStateData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro c t rfl
  rfl⟩

end GapTapeStateData.Proofs
