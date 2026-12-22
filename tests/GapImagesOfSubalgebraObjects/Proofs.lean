import GapImagesOfSubalgebraObjects.Article

namespace GapImagesOfSubalgebraObjects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.b
  let _ := D.u
  let _ := D.v
  exact Subalgebra.gc_map_comap D.f D.s D.t⟩

end GapImagesOfSubalgebraObjects.Proofs
