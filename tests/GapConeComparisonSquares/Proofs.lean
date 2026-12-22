import GapConeComparisonSquares.Article

namespace GapConeComparisonSquares.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  exact congrArg CategoryTheory.Arrow.mk (CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂ x.2.2.2.2.2.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  exact congrArg CategoryTheory.Arrow.mk (CochainComplex.mappingConeCompHomotopyEquiv_hom_inv_id x.2.2.2.1 x.2.2.2.2)⟩

end GapConeComparisonSquares.Proofs
