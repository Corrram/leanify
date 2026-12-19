import GapImagesOfNonUnitalSubalgebraObjects.Article

namespace GapImagesOfNonUnitalSubalgebraObjects.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.b
  let _ := D.u
  let _ := D.v
  exact NonUnitalSubalgebra.gc_map_comap D.f D.s D.t⟩

end GapImagesOfNonUnitalSubalgebraObjects.Proofs
