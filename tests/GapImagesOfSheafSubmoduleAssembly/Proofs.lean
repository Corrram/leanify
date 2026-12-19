import GapImagesOfSheafSubmoduleAssembly.Article

namespace GapImagesOfSheafSubmoduleAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.c
  exact D.k D.f D.t⟩

end GapImagesOfSheafSubmoduleAssembly.Proofs
