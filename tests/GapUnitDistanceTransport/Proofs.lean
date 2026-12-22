import GapUnitDistanceTransport.Article

namespace GapUnitDistanceTransport.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,W,G,H,E,a,U,f,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,h,G,E,a,x,v⟩
  rfl⟩

end GapUnitDistanceTransport.Proofs
