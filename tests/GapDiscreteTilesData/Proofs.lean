import GapDiscreteTilesData.Article

namespace GapDiscreteTilesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro p i rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro p i rfl
  rfl⟩

end GapDiscreteTilesData.Proofs
