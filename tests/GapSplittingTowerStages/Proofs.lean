import GapSplittingTowerStages.Article

namespace GapSplittingTowerStages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ d
  let _ := (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).2.1
  let _ := (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).2.2
  exact map_zero (algebraMap K (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).1)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ d h
  exact Polynomial.SplittingFieldAux.splits d.val.2 d.val.1 h⟩

end GapSplittingTowerStages.Proofs
