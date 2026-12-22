import GapMulLocalizationFactors.Article

namespace GapMulLocalizationFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ Y _ x
  exact (Localization.mulEquivOfQuotient_mk (f := x.2.2) 1 ⟨_,Submonoid.mem_powers _⟩).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ Y _ x
  apply Submonoid.LocalizationMap.AwayMap.lift_eq (g := x.2.2.toMonoidHom)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ Y _ x
  apply Submonoid.LocalizationMap.AwayMap.lift_eq (g := x.2.2.toMonoidHom)⟩

end GapMulLocalizationFactors.Proofs
