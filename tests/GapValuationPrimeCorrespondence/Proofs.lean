import GapValuationPrimeCorrespondence.Article

namespace GapValuationPrimeCorrespondence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,R,p⟩
  let := k
  exact R.primeSpectrumEquiv.symm_apply_apply p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,R,S⟩
  let := k
  exact R.primeSpectrumOrderEquiv.apply_symm_apply S⟩

end GapValuationPrimeCorrespondence.Proofs
