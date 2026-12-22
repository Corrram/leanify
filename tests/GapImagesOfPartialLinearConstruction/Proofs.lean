import GapImagesOfPartialLinearConstruction.Article

namespace GapImagesOfPartialLinearConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  exact map_add D.f D.y D.z⟩

end GapImagesOfPartialLinearConstruction.Proofs
