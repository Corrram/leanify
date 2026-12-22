import GapImagesOfEuclideanAssembly.Article

namespace GapImagesOfEuclideanAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.y D.v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.t D.y D.s⟩

end GapImagesOfEuclideanAssembly.Proofs
