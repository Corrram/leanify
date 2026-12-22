import GapHopfQuotientMaps.Article

namespace GapHopfQuotientMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, I, ⟨g⟩, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, I, ⟨g⟩, x⟩
  rfl⟩

end GapHopfQuotientMaps.Proofs
