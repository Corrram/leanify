import GapImagesOfScalarInclusions.Article

namespace GapImagesOfScalarInclusions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  intro b
  exact (Algebra.smul_def D.c b).symm⟩

end GapImagesOfScalarInclusions.Proofs
