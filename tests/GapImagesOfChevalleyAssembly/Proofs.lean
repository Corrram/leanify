import GapImagesOfChevalleyAssembly.Article

namespace GapImagesOfChevalleyAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.c D.j D.m⟩

end GapImagesOfChevalleyAssembly.Proofs
