import GapValuationPairTests.Article

namespace GapValuationPairTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x h
  let _ := x.2.2.1
  let _ := x.2.2.2.1
  let v := x.2.2.2.2.1
  let w := x.2.2.2.2.2
  let _ := ValuativeRel.ofValuation (w.comap (algebraMap R A))
  change Valuation.HasExtension v w at h
  exact ⟨fun a b => (h.val_isEquiv_comap a b).symm⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x h
  let _ := x.2.2.1
  let _ := x.2.2.2.1
  let v := x.2.2.2.2.1
  let w := x.2.2.2.2.2
  let _ := ValuativeRel.ofValuation (w.comap (algebraMap R A))
  change Valuation.Compatible v at h
  exact ⟨fun a b => (h.vle_iff_le a b).symm⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ x a h
  let _ := x.2.2.2.1
  let w := x.2.2.2.2.2
  let _ : Valuation.IsTrivialOn R w := h
  exact Valuation.IsTrivialOn.valuation_algebraMap_le_one w a⟩

end GapValuationPairTests.Proofs
