import GapTreePositionsData.Article

namespace GapTreePositionsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro m i rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro P t h m s ⟨rfl,rfl⟩
  rfl⟩

end GapTreePositionsData.Proofs
