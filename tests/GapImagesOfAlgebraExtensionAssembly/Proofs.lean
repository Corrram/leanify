import GapImagesOfAlgebraExtensionAssembly.Article

namespace GapImagesOfAlgebraExtensionAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.s
  let _ := D.a
  let _ := D.u
  let _ := D.v
  let _ := D.w
  let _ := D.t
  change algebraMap D.A D.S (D.f D.y * D.f D.z) = _
  rw [map_mul, D.h, D.h]⟩

end GapImagesOfAlgebraExtensionAssembly.Proofs
