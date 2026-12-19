import GapImagesOfAdjointModuleEquivalence.Article

namespace GapImagesOfAdjointModuleEquivalence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.l
  let _ := D.u
  rw [← D.h]
  exact D.i _⟩

end GapImagesOfAdjointModuleEquivalence.Proofs
