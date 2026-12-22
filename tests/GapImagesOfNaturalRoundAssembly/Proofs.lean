import GapImagesOfNaturalRoundAssembly.Article

namespace GapImagesOfNaturalRoundAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ⟨D.k D.s, D.t D.y D.i⟩⟩

end GapImagesOfNaturalRoundAssembly.Proofs
