import GapQuotientActionRestriction.Article

namespace GapQuotientActionRestriction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,H,⟨h⟩,⟨k⟩,z,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,B,H,m,f,⟨h⟩,u⟩
  rfl⟩

end GapQuotientActionRestriction.Proofs
