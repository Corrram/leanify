import GapPrimeLocalizationSpectra.Article

namespace GapPrimeLocalizationSpectra.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x h
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  exact congrArg (Sigma.mk x.1) ((IsLocalization.orderIsoOfPrime x.1 (Localization x.1)).apply_symm_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x h
  exact h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ x
  exact congrArg (Sigma.mk x.1) ((IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime x.1.asIdeal) x.1.asIdeal).apply_symm_apply x.2)⟩

end GapPrimeLocalizationSpectra.Proofs
