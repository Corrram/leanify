import GapInducedGraphRestrictions.Article

namespace GapInducedGraphRestrictions.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,W,G,H,s,t,f,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,W,G,H,s,t,f,h,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,G,s,t,h,x⟩
  rfl⟩

end GapInducedGraphRestrictions.Proofs
