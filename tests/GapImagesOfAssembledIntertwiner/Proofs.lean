import GapImagesOfAssembledIntertwiner.Article

namespace GapImagesOfAssembledIntertwiner.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  let _ := D.g
  exact DFunLike.congr_fun (D.h D.t) D.y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.l D.y⟩

end GapImagesOfAssembledIntertwiner.Proofs
