import GapValuationIntegralClosures.Article

namespace GapValuationIntegralClosures.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,v,L,l,a,R,r,b,c,⟨s⟩,⟨h⟩,x⟩
  exact (ValuationSubring.equiv v L R).apply_symm_apply x⟩

end GapValuationIntegralClosures.Proofs
