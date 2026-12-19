import GapDividedPowerRestrictions.Article

namespace GapDividedPowerRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,d,J,h,n,x⟩
  classical
  exact DividedPowers.IsSubDPIdeal.dpow_eq_of_mem d h.down x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,d,U,h⟩
  exact DividedPowers.SubDPIdeal.span_carrier_eq_dpow_span d h.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,d,f,h,x⟩
  rfl⟩

end GapDividedPowerRestrictions.Proofs
