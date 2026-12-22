import GapGraphWalkRestrictions.Article

namespace GapGraphWalkRestrictions.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,i,j,p⟩
  exact p.map_mapToSubgraph_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,i,j,p,s,h⟩
  exact SimpleGraph.Walk.map_induce (s := s) p h.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro n
  exact cycleGraph.isCycle_cycle⟩

end GapGraphWalkRestrictions.Proofs
