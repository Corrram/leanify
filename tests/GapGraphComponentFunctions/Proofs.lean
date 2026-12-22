import GapGraphComponentFunctions.Article

namespace GapGraphComponentFunctions.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,A,f,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,C⟩
  exact C.coe_toSubgraph⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,W,G,H,f,C,x⟩
  exact (SimpleGraph.ConnectedComponent.isoEquivSupp f C).symm_apply_apply x⟩

end GapGraphComponentFunctions.Proofs
