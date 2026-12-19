import GapImagesOfSaturationAssembly.Article

namespace GapImagesOfSaturationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  exact ⟨fun h => D.h h, fun h => D.S.mul_mem h.1 h.2⟩⟩

end GapImagesOfSaturationAssembly.Proofs
