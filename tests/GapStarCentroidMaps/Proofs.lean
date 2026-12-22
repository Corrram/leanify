import GapStarCentroidMaps.Article

namespace GapStarCentroidMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ _ z
  rfl⟩

end GapStarCentroidMaps.Proofs
