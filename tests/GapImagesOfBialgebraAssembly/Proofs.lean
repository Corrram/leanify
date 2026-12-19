import GapImagesOfBialgebraAssembly.Article

namespace GapImagesOfBialgebraAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.m D.y D.z⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  let _ := D.c
  rw [← D.m]
  exact D.j _⟩

end GapImagesOfBialgebraAssembly.Proofs
