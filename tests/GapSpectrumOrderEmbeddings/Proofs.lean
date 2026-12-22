import GapSpectrumOrderEmbeddings.Article

namespace GapSpectrumOrderEmbeddings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,p,q⟩
  exact PrimeSpectrum.nhdsOrderEmbedding.le_iff_le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,P,Q⟩
  exact (PrimeSpectrum.closedsEmbedding R).le_iff_le⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,p⟩
  exact (PrimeSpectrum.sigmaToPiHomeo (fun _ : Fin 3 => R)).apply_symm_apply p⟩

end GapSpectrumOrderEmbeddings.Proofs
