import GapImagesOfCoalgebraAssembly.Article

namespace GapImagesOfCoalgebraAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  exact DFunLike.congr_fun D.h D.y⟩

end GapImagesOfCoalgebraAssembly.Proofs
