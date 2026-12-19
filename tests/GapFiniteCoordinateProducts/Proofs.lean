import GapFiniteCoordinateProducts.Article

namespace GapFiniteCoordinateProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro ⟨I, B, b, s, t⟩
  exact congrArg (Nat.cast : ℕ → ℝ) (Finset.card_dfinsupp s t)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n, d, f⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, B, R, a, b, r, f, g, x, y⟩
  rfl⟩

end GapFiniteCoordinateProducts.Proofs
