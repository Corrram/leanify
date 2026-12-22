import GapMultipartiteAdjacency.Article

namespace GapMultipartiteAdjacency.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, V, x, y⟩ h
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, G, x, y⟩ h
  exact h⟩

end GapMultipartiteAdjacency.Proofs
