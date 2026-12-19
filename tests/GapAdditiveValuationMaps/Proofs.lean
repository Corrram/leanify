import GapAdditiveValuationMaps.Article

namespace GapAdditiveValuationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,G,g,H,j,f,h,k,v,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,G,g,f,h,k,l,m,x⟩
  rfl⟩

end GapAdditiveValuationMaps.Proofs
