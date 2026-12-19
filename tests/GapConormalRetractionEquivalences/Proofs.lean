import GapConormalRetractionEquivalences.Article

namespace GapConormalRetractionEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨z⟩,⟨d⟩,x⟩
  exact (retractionKerToTensorEquivSection (R := R) z d).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨d⟩,x⟩
  exact (retractionKerCotangentToTensorEquivSection (R := R) d).apply_symm_apply x⟩

end GapConormalRetractionEquivalences.Proofs
