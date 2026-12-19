import GapImagesOfBilinearImage.Article

namespace GapImagesOfBilinearImage.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  exact Submodule.apply_mem_map₂ D.f D.v.property D.w.property⟩

end GapImagesOfBilinearImage.Proofs
