import GapWalkGraphMaps.Article

namespace GapWalkGraphMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, G, a, b, w, i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, G, a, b, w, d, ⟨h⟩, i⟩
  rfl⟩

end GapWalkGraphMaps.Proofs
