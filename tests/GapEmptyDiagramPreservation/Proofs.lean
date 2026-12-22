import GapEmptyDiagramPreservation.Article

namespace GapEmptyDiagramPreservation.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,G,⟨h⟩,⟨k⟩⟩
  exact (isLimitOfHasTerminalOfPreservesLimit G).hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,G,⟨h⟩,⟨k⟩⟩
  exact (isColimitOfHasInitialOfPreservesColimit G).hom_ext _ _⟩

end GapEmptyDiagramPreservation.Proofs
