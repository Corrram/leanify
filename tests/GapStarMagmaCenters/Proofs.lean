import GapStarMagmaCenters.Article

namespace GapStarMagmaCenters.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

end GapStarMagmaCenters.Proofs
