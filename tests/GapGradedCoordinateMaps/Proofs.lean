import GapGradedCoordinateMaps.Article

namespace GapGradedCoordinateMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, a, G, g, n, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, a, G, g, x⟩
  rfl⟩

end GapGradedCoordinateMaps.Proofs
