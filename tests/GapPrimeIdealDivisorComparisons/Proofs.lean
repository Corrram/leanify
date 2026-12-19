import GapPrimeIdealDivisorComparisons.Article

namespace GapPrimeIdealDivisorComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,⟨d⟩,⟨z⟩,⟨t⟩,p,⟨h⟩,⟨k⟩,x⟩
  exact (IsDedekindDomain.HeightOneSpectrum.equivPrimesOver S k).apply_symm_apply x⟩

end GapPrimeIdealDivisorComparisons.Proofs
