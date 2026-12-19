import GapHomotopySquareTriangles.Article

namespace GapHomotopySquareTriangles.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X⟩
  intro Y Z W f g p q H
  exact CochainComplex.mappingCone.trianglehMapOfHomotopy_hom₁ H⟩

end GapHomotopySquareTriangles.Proofs
