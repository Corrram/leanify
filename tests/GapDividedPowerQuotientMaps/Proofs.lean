import GapDividedPowerQuotientMaps.Article

namespace GapDividedPowerQuotientMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,d,S,t,f,h,g,n,x⟩
  have e := DividedPowers.Quotient.OfSurjective.dpow_apply d h.down rfl g.down (n := n) x.property
  exact ⟨e,e⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,d,J,h,n,x⟩
  have e := DividedPowers.Quotient.dpow_apply d h.down (n := n) x.property
  exact ⟨e,e⟩⟩

end GapDividedPowerQuotientMaps.Proofs
