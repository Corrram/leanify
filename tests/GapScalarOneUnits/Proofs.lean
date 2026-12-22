import GapScalarOneUnits.Article

namespace GapScalarOneUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ _ x
  rfl⟩

end GapScalarOneUnits.Proofs
