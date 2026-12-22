import GapPartitionedGraphs.Article

namespace GapPartitionedGraphs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, G, P, v, w, n⟩ h
  exact P.partOfVertex_ne_of_adj (v := v) (w := w) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, G, P, v, w, n⟩ h
  exact ⟨P, h⟩⟩

end GapPartitionedGraphs.Proofs
