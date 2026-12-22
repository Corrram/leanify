import GapGraphEdgeEncodings.Article

namespace GapGraphEdgeEncodings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,d,G,v,x⟩
  exact (G.incidenceSetEquivNeighborSet v).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,W,G,H,x⟩
  exact ((SimpleGraph.edgeSetSumEquiv (G := G) (H := H))).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,G,H⟩
  exact (SimpleGraph.edgeSetEmbedding V).map_rel_iff⟩

end GapGraphEdgeEncodings.Proofs
