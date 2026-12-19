import GapConnectingIsomorphisms.Article

namespace GapConnectingIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, S, i, j, ⟨h⟩, ⟨r⟩, ⟨u⟩, ⟨w⟩⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, S, T, i, j, ⟨h⟩, ⟨k⟩, ⟨r⟩, f⟩
  rfl⟩

end GapConnectingIsomorphisms.Proofs
