import GapRankOneValues.Article

namespace GapRankOneValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ v
  let _ := v.property
  exact ⟨Valuation.IsRankOneDiscrete.generator'_zpowers_eq_top v.val, Valuation.IsRankOneDiscrete.generator'_lt_one v.val⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ G _ v
  let _ := v.property
  exact Units.ne_zero (Valuation.IsRankOneDiscrete.generator v.val)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ G _ v x h
  let _ := v.2
  exact Valuation.norm_eq_zero v.1 h⟩

end GapRankOneValues.Proofs
