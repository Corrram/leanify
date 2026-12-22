import GapContinuedData.Article

namespace GapContinuedData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro K _ _ _ x _ rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro K _ _ _ x _ _ rfl
  rfl⟩

end GapContinuedData.Proofs
