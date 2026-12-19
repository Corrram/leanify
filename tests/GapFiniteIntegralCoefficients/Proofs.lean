import GapFiniteIntegralCoefficients.Article

namespace GapFiniteIntegralCoefficients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X f
  exact FreeAbelianGroup.toFinsupp_toFreeAbelianGroup f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X f
  exact Finsupp.toFreeAbelianGroup_toFinsupp f⟩

end GapFiniteIntegralCoefficients.Proofs
