import GapUniversalGeneratorFamilies.Article

namespace GapUniversalGeneratorFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d
  rfl⟩

end GapUniversalGeneratorFamilies.Proofs
