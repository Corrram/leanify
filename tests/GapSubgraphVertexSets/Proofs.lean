import GapSubgraphVertexSets.Article

namespace GapSubgraphVertexSets.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,W,G,H,f,K⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,H,K,h⟩
  exact SimpleGraph.Subgraph.inclusion.injective h.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,G,H,s,h,x⟩
  exact (H.coeInduceIso s h.down).symm_apply_apply x⟩

end GapSubgraphVertexSets.Proofs
