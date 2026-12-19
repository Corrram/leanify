import GapImagesOfValuationRingAssembly.Article

namespace GapImagesOfValuationRingAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.k
  change D.y.val / D.z.val ∈ D.S ∨ _
  simpa only [inv_div] using D.h (D.y.val / D.z.val) (div_ne_zero D.y.ne_zero D.z.ne_zero)⟩

end GapImagesOfValuationRingAssembly.Proofs
