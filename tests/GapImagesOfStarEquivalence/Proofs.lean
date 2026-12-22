import GapImagesOfStarEquivalence.Article

namespace GapImagesOfStarEquivalence.Proofs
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
  let _ := D.s
  rw [← D.h D.y]
  exact D.e.symm_apply_apply _⟩

end GapImagesOfStarEquivalence.Proofs
