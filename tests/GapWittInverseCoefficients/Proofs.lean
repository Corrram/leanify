import GapWittInverseCoefficients.Article

namespace GapWittInverseCoefficients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,a,h⟩
  exact WittVector.coe_mkUnit h.down⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,a,h,n⟩
  change WittVector.inverseCoeff a f (n+1) = _
  rw [WittVector.inverseCoeff]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro f
  exact WittVector.quotientPEquiv_mk f⟩

end GapWittInverseCoefficients.Proofs
