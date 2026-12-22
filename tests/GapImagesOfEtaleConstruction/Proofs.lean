import GapImagesOfEtaleConstruction.Article

namespace GapImagesOfEtaleConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.t.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.t.2⟩

end GapImagesOfEtaleConstruction.Proofs
