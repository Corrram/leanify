import GapOrderedValuePairs.Article

namespace GapOrderedValuePairs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ x
  exact LinearOrderedCommGroupWithZero.inl_mul_inr_eq_coe_toLex x.1.property x.2.property⟩

end GapOrderedValuePairs.Proofs
