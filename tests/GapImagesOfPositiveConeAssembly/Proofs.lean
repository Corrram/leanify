import GapImagesOfPositiveConeAssembly.Article

namespace GapImagesOfPositiveConeAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h ⟨D.y,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.p⟩

end GapImagesOfPositiveConeAssembly.Proofs
