import GapIdealSheafReconstruction.Article

namespace GapIdealSheafReconstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,I⟩
  dsimp only
  rw [AlgebraicGeometry.Scheme.IdealSheafData.gci.choice_eq, AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals_ideal]⟩

end GapIdealSheafReconstruction.Proofs
