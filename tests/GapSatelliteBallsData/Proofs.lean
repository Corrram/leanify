import GapSatelliteBallsData.Article

namespace GapSatelliteBallsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ C x rfl
  exact ⟨(), rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ C r rfl
  exact ⟨(), rfl⟩⟩

end GapSatelliteBallsData.Proofs
