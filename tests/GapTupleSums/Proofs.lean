import GapTupleSums.Article

namespace GapTupleSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro s
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro s
  rfl⟩

end GapTupleSums.Proofs
