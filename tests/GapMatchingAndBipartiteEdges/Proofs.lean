import GapMatchingAndBipartiteEdges.Article

namespace GapMatchingAndBipartiteEdges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,M,⟨h⟩⟩
  exact SimpleGraph.Subgraph.IsMatching.toEdge.surjective h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,s,t,⟨h⟩⟩
  classical
  exact (SimpleGraph.IsBipartiteWith.edgeSetEmbeddingCompleteBipartiteGraph h).injective⟩

end GapMatchingAndBipartiteEdges.Proofs
