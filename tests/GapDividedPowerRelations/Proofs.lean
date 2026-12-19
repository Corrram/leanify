import GapDividedPowerRelations.Article

namespace GapDividedPowerRelations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, p, q, ⟨h⟩⟩
  apply Submodule.subset_span
  exact ⟨p, q, h, sub_add_cancel p q⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, a, I, x⟩
  classical
  simp [DividedPowers.RatAlgebra.dpow, DividedPowers.OfInvertibleFactorial.dpow]⟩

end GapDividedPowerRelations.Proofs
