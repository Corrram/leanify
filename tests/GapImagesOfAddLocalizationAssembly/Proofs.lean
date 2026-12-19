import GapImagesOfAddLocalizationAssembly.Article

namespace GapImagesOfAddLocalizationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.m
  let _ := D.n
  exact map_add D.f D.y D.z.val⟩

end GapImagesOfAddLocalizationAssembly.Proofs
