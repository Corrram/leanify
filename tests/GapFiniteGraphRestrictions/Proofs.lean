import GapFiniteGraphRestrictions.Article

namespace GapFiniteGraphRestrictions.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,i,j,h⟩
  exact ⟨singletonFinsubgraph_le_adj_left, singletonFinsubgraph_le_adj_right⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,W,G,H,K,f⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,W,G,H,K⟩
  rfl⟩

end GapFiniteGraphRestrictions.Proofs
