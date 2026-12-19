import GapContinuedFractionIterations.Article

namespace GapContinuedFractionIterations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ _ _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ _ _ _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ _ _ _ x
  rfl⟩

end GapContinuedFractionIterations.Proofs
