import GapRectangularBlocks.Article

namespace GapRectangularBlocks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, C, D, R, z, M⟩
  exact congrArg (fun N => (⟨A, B, C, D, R, z, N⟩ : PartitionedMatrix)) (Matrix.fromBlocks_toBlocks M)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, C, D, R, z, P, Q, S, T⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, B, C, D, R, z, M⟩ h
  exact h⟩

end GapRectangularBlocks.Proofs
