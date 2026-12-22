import GapCentralSeries.Article

namespace GapCentralSeries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ S h
  exact Subgroup.ascending_central_series_le_upper S h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ S h
  exact Subgroup.descending_central_series_ge_lower S h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ S h
  exact congrArg (fun T : Subgroup G => (T : Set G)) h.1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ S h
  exact AddSubgroup.ascending_central_series_le_upper S h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ S h
  exact AddSubgroup.descending_central_series_ge_lower S h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ S h
  exact congrArg (fun T : AddSubgroup G => (T : Set G)) h.1⟩

end GapCentralSeries.Proofs
