import GapImagesOfAntidiagonalAssembly.Article

namespace GapImagesOfAntidiagonalAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h.mpr rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.k.mpr rfl⟩

end GapImagesOfAntidiagonalAssembly.Proofs
