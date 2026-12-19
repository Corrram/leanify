import GapImagesOfNormalizationShear.Article

namespace GapImagesOfNormalizationShear.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.k
  simp [NoetherNormalization.T1]⟩

end GapImagesOfNormalizationShear.Proofs
