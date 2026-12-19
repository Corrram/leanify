import GapBundledTopologicalMaps.Article

namespace GapBundledTopologicalMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ _ D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ _ D
  rfl⟩

end GapBundledTopologicalMaps.Proofs
