import GapFiniteNormalPreimages.Article

namespace GapFiniteNormalPreimages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ H _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ H _ x
  rfl⟩

end GapFiniteNormalPreimages.Proofs
