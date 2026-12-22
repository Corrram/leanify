import GapGroupCoboundaryInclusions.Article

namespace GapGroupCoboundaryInclusions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,x⟩
  rfl⟩

end GapGroupCoboundaryInclusions.Proofs
