import GapImagesOfContinuousIntertwiner.Article

namespace GapImagesOfContinuousIntertwiner.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  let _ := D.t
  let _ := D.a
  let _ := D.g
  exact D.e.symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  let _ := D.t
  let _ := D.a
  let _ := D.g
  exact DFunLike.congr_fun (D.h D.b) D.y⟩

end GapImagesOfContinuousIntertwiner.Proofs
