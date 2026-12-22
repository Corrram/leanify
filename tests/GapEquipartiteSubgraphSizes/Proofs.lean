import GapEquipartiteSubgraphSizes.Article

namespace GapEquipartiteSubgraphSizes.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,r,t,f⟩
  exact (SimpleGraph.CompleteEquipartiteSubgraph.ofCopy f).card_verts⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,r,t,K⟩
  exact K.toCopy.injective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,v,d,G,a,r,h⟩
  let := v
  let := d
  let := a
  exact h.down.card_parts⟩

end GapEquipartiteSubgraphSizes.Proofs
