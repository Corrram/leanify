import GapRestrictedSectionData.Article

namespace GapRestrictedSectionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro s t rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro t s rfl
  rfl⟩

end GapRestrictedSectionData.Proofs
