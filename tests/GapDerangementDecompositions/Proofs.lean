import GapDerangementDecompositions.Article

namespace GapDerangementDecompositions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,d,x⟩
  let := d
  exact (derangements.derangementsOptionEquivSigmaAtMostOneFixedPoint (α := A)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,d,x⟩
  let := d
  exact (derangements.derangementsRecursionEquiv (α := A)).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,d⟩
  let := d
  exact derangements.Equiv.RemoveNone.fiber_none⟩

end GapDerangementDecompositions.Proofs
