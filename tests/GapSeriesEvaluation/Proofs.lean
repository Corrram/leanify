import GapSeriesEvaluation.Article

namespace GapSeriesEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property.1
  let _ := x.1.2.2.2.property.2.1
  let _ := x.1.2.2.2.property.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.2
  exact congrArg (Sigma.mk x.1) (congrFun (PowerSeries.coe_aeval (R := R) x.2.1.property) x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property.1
  let _ := x.1.2.2.2.property.2.1
  let _ := x.1.2.2.2.property.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.2
  exact congrArg (Sigma.mk x.1) (congrFun (PowerSeries.coe_eval₂Hom (continuous_algebraMap R x.1.1) x.2.1.property) x.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d x _ hx
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property.1
  let _ := x.1.2.2.2.property.2.1
  let _ := x.1.2.2.2.property.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.2
  exact (congrArg (PowerSeries.aeval (R := R) x.2.1.property) hx).trans (map_zero _)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ d x _
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property.1
  let _ := x.1.2.2.2.property.2.1
  let _ := x.1.2.2.2.property.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.2
  exact congrArg (Sigma.mk x.1) (congrFun (MvPowerSeries.coe_aeval (R := R) x.2.2.1.property) x.2.2.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ d x _
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property.1
  let _ := x.1.2.2.2.property.2.1
  let _ := x.1.2.2.2.property.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.2
  exact congrArg (Sigma.mk x.1) (congrFun (MvPowerSeries.coe_eval₂Hom (continuous_algebraMap R x.1.1) x.2.2.1.property) x.2.2.2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ d x _ hx
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property.1
  let _ := x.1.2.2.2.property.2.1
  let _ := x.1.2.2.2.property.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.1
  let _ := x.1.2.2.2.property.2.2.2.2.2.2.2
  exact (congrArg (MvPowerSeries.aeval (R := R) x.2.2.1.property) hx).trans (map_zero _)⟩

end GapSeriesEvaluation.Proofs
