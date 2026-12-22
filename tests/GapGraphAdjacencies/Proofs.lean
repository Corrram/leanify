import GapGraphAdjacencies.Article

namespace GapGraphAdjacencies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, G, u, v⟩ h
  exact (Graph.ofSimpleGraph_adj_iff u v).mpr h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, G, u, v⟩ h
  exact (Graph.ofSimpleGraph_adj_iff u v).mp h.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, W, u, v⟩
  exact Or.inl ⟨rfl, rfl⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, W, u, v⟩
  exact Or.inr ⟨rfl, rfl⟩⟩

end GapGraphAdjacencies.Proofs
