import GapImagesOfSumExtensions.Article

namespace GapImagesOfSumExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  funext i
  cases i <;> simp [Sum.elimZeroRight, Sum.elimZeroLeft]⟩

end GapImagesOfSumExtensions.Proofs
