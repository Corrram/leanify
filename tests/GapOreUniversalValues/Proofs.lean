import GapOreUniversalValues.Article

namespace GapOreUniversalValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ D
  rfl⟩

end GapOreUniversalValues.Proofs
