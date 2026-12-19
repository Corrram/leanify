import GapImagesOfTranslationRelationAssembly.Article

namespace GapImagesOfTranslationRelationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  let _ := D.m
  exact ⟨fun h => by simpa only [neg_vadd_vadd] using D.h (-D.t) h, D.h D.t⟩⟩

end GapImagesOfTranslationRelationAssembly.Proofs
