import GapGraphAdjacencyLabels.Article

namespace GapGraphAdjacencyLabels.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,h⟩
  let := h
  exact toTopEdgeLabeling_labelGraph G⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,W,A,C,f,x,y,h⟩
  rfl⟩

end GapGraphAdjacencyLabels.Proofs
