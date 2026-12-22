import GapDerivationCoefficientEvaluation.Article

namespace GapDerivationCoefficientEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,d,f,n⟩
  exact d.mapCoeffs_apply f n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,d⟩
  exact d.mapCoeffs_X⟩

end GapDerivationCoefficientEvaluation.Proofs
