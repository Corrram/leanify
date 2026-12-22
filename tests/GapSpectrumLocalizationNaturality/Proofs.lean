import GapSpectrumLocalizationNaturality.Article

namespace GapSpectrumLocalizationNaturality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,f⟩
  exact PrimeSpectrum.mapPiLocalization_naturality f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,f,h⟩
  exact MaximalSpectrum.mapPiLocalization_naturality f h.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,x⟩
  exact DFunLike.congr_fun (PrimeSpectrum.piLocalizationToMaximal_comp_toPiLocalization (R := R)) x⟩

end GapSpectrumLocalizationNaturality.Proofs
