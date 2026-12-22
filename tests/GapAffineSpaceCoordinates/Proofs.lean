import GapAffineSpaceCoordinates.Article

namespace GapAffineSpaceCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, X, S, f, v, i⟩
  exact congrArg (fun y => (⟨X, y⟩ : AffineGlobalValue)) (AlgebraicGeometry.AffineSpace.homOfVector_appTop_coord f v i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, J, S, f, j⟩
  exact congrArg (fun y => (⟨AlgebraicGeometry.AffineSpace I S, y⟩ : AffineGlobalValue)) (AlgebraicGeometry.AffineSpace.reindex_appTop_coord f S j)⟩

end GapAffineSpaceCoordinates.Proofs
