import GapImagesOfQuadraticAssembly.Article

namespace GapImagesOfQuadraticAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  change D.q _ = _
  rw [← two_smul D.R D.y, D.h]⟩

end GapImagesOfQuadraticAssembly.Proofs
