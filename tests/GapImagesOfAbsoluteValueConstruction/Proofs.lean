import GapImagesOfAbsoluteValueConstruction.Article

namespace GapImagesOfAbsoluteValueConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  let _ := D.o
  rw [← map_mul]
  exact D.t _ _⟩

end GapImagesOfAbsoluteValueConstruction.Proofs
