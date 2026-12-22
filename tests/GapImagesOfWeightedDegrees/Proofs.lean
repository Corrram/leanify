import GapImagesOfWeightedDegrees.Article

namespace GapImagesOfWeightedDegrees.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact MvPolynomial.weightedTotalDegree'_eq_bot_iff D.w D.p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  apply MvPolynomial.decompose'_apply⟩

end GapImagesOfWeightedDegrees.Proofs
