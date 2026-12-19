import GapPrimeSpectrumFiberComparisons.Article

namespace GapPrimeSpectrumFiberComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,p,x⟩
  exact (PrimeSpectrum.preimageEquivFiber R S p).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,p,x⟩
  exact (PrimeSpectrum.preimageOrderIsoFiber R S p).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,p,x⟩
  exact (PrimeSpectrum.preimageHomeomorphFiber R S p).apply_symm_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,a,p,x⟩
  exact (PrimeSpectrum.primesOverOrderIsoFiber R S p.asIdeal).apply_symm_apply x⟩

end GapPrimeSpectrumFiberComparisons.Proofs
