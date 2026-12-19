import GapImagesOfModuleLocalAssembly.Article

namespace GapImagesOfModuleLocalAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.c
  let _ := D.a
  let _ := D.b
  exact (D.s D.i).epi⟩

end GapImagesOfModuleLocalAssembly.Proofs
