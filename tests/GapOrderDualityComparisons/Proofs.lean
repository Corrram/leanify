import GapOrderDualityComparisons.Article

namespace GapOrderDualityComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  exact (preordToPartOrdCompToDualIsoToDualCompPreordToPartOrd.app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X
  exact (latToBddLatCompDualIsoDualCompLatToBddLat.app X).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X
  exact (nonemptyFinLinOrdDualCompForgetToFinPartOrd.app X).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X
  exact (SemilatSupCatEquivSemilatInfCat.unitIso.app X).hom_inv_id⟩

end GapOrderDualityComparisons.Proofs
