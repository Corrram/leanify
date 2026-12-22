import GapWalkEdgeRemoval.Article

namespace GapWalkEdgeRemoval.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,i,j,p,s,h⟩
  exact SimpleGraph.Walk.mapLe_toDeleteEdges_eq s h.down⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,i,j,p,e,h⟩
  exact SimpleGraph.Walk.mapLe_toDeleteEdges_eq {e} (p := p) (by intro a ha he; exact h.down ((Set.mem_singleton_iff.mp he) ▸ ha))⟩

end GapWalkEdgeRemoval.Proofs
