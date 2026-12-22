import GapImagesOfValuationConstruction.Article

namespace GapImagesOfValuationConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  change D.f _ ≤ _
  rw [← map_mul]
  simpa only [max_self] using D.t (D.y * D.z) (D.y * D.z)⟩

end GapImagesOfValuationConstruction.Proofs
