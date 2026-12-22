import GapCentralSeriesSteps.Article

namespace GapCentralSeriesSteps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d x h
  exact Subgroup.upperCentralSeries_mono G (Nat.le_succ d.1) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d h
  exact top_unique (le_trans (h.symm.trans d.2.property).le (Subgroup.upperCentralSeries_mono G (Nat.le_succ d.1)))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ d x h
  exact AddSubgroup.upperCentralSeries_mono G (Nat.le_succ d.1) h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ d h
  exact top_unique (le_trans (h.symm.trans d.2.property).le (AddSubgroup.upperCentralSeries_mono G (Nat.le_succ d.1)))⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ x
  let _ := x.property
  exact (MonoidHom.transferCenterPow G x.val).property⟩

end GapCentralSeriesSteps.Proofs
