import GapTreeReconstruction.Article

namespace GapTreeReconstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨B,t⟩
  induction t with
  | mk a f ih => exact congrArg (WType.mk a) (funext ih)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨c,b⟩
  rfl⟩

end GapTreeReconstruction.Proofs
