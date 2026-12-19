import GapPullbackDiagonalCoordinates.Article

namespace GapPullbackDiagonalCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,g,p⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro p
  exact (Bundle.TotalSpace.toProd ℕ ℤ).symm_apply_apply p⟩

end GapPullbackDiagonalCoordinates.Proofs
