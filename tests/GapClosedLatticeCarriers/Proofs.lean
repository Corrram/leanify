import GapClosedLatticeCarriers.Article

namespace GapClosedLatticeCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,s,x⟩
  intro u v
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,s,x⟩
  intro u v
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,s,x⟩
  intro u
  rfl⟩

end GapClosedLatticeCarriers.Proofs
