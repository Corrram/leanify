import GapFreeRingRestrictions.Article

namespace GapFreeRingRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,x⟩
  exact FreeRing.coe_of x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,x⟩
  exact FreeRing.coe_of x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,x⟩
  exact FreeRing.coe_of x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,s,x⟩
  classical
  simp [FreeCommRing.restriction_of, x.property]⟩

end GapFreeRingRestrictions.Proofs
