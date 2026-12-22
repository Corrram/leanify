import GapBoundedGroundSets.Article

namespace GapBoundedGroundSets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,E,P,z,s,h,t,r⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,E,P,z,s,h,r,t⟩
  rfl⟩

end GapBoundedGroundSets.Proofs
