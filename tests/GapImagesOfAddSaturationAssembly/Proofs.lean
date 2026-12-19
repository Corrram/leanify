import GapImagesOfAddSaturationAssembly.Article

namespace GapImagesOfAddSaturationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  exact ⟨fun h => D.h h, fun h => D.S.add_mem h.1 h.2⟩⟩

end GapImagesOfAddSaturationAssembly.Proofs
