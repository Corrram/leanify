import GapAddLocalizationFactors.Article

namespace GapAddLocalizationFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ Y _ x
  exact (AddLocalization.addEquivOfQuotient_mk (f := x.2.2) 0 ⟨_,AddSubmonoid.mem_multiples _⟩).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ Y _ x
  apply AddSubmonoid.LocalizationMap.AwayMap.lift_eq (g := x.2.2.toAddMonoidHom)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ Y _ x
  apply AddSubmonoid.LocalizationMap.AwayMap.lift_eq (g := x.2.2.toAddMonoidHom)⟩

end GapAddLocalizationFactors.Proofs
