import GapImagesOfOrderedRoundAssembly.Article

namespace GapImagesOfOrderedRoundAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ⟨D.h D.i D.y, D.k D.y D.i⟩⟩

end GapImagesOfOrderedRoundAssembly.Proofs
