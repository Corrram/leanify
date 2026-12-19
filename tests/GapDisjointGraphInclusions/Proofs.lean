import GapDisjointGraphInclusions.Article

namespace GapDisjointGraphInclusions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, G, H, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, Y, G, H, y⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, Y, G, H, f, x⟩
  rfl⟩

end GapDisjointGraphInclusions.Proofs
