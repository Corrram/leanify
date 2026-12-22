import GapImagesOfRepresentationAssembly.Article

namespace GapImagesOfRepresentationAssembly.Proofs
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
  exact DFunLike.congr_fun (map_mul D.f D.s D.tG) D.y⟩

end GapImagesOfRepresentationAssembly.Proofs
