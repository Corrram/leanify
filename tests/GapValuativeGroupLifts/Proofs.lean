import GapValuativeGroupLifts.Article

namespace GapValuativeGroupLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,v,A,f,x,s⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,v,A,f,⟨x,s⟩,y,t⟩
  rfl⟩

end GapValuativeGroupLifts.Proofs
