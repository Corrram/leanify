import GapLocalizationProductEvaluations.Article

namespace GapLocalizationProductEvaluations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M⟩
  exact Localization.mapPiEvalRingHom_bijective (R := fun _ : Fin 2 => R) (i := 0) M⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,P⟩
  exact Localization.AtPrime.mapPiEvalRingHom_bijective (R := fun _ : Fin 2 => R) (i := 0) P.asIdeal⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,P,x⟩
  exact (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M P.asIdeal).apply_symm_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,M,I,J⟩
  exact map_inf (IsLocalization.mapFrameHom M (Localization M)) I J⟩

end GapLocalizationProductEvaluations.Proofs
