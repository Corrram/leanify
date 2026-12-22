import GapSpectrumRepresentatives.Article

namespace GapSpectrumRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,p⟩
  exact (PrimeSpectrum.equivSubtype R).symm_apply_apply p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,p⟩
  exact (MaximalSpectrum.equivSubtype R).symm_apply_apply p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,e,p⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,p⟩
  exact PrimeSpectrum.primeSpectrumProdHomeo.apply_symm_apply p⟩

end GapSpectrumRepresentatives.Proofs
