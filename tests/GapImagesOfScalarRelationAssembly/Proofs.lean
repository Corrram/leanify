import GapImagesOfScalarRelationAssembly.Article

namespace GapImagesOfScalarRelationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  let _ := D.m
  exact ⟨fun h => by simpa only [inv_smul_smul] using D.h D.t⁻¹ h, D.h D.t⟩⟩

end GapImagesOfScalarRelationAssembly.Proofs
