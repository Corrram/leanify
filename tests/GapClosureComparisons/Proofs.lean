import GapClosureComparisons.Article

namespace GapClosureComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ d x _
  let _ := x.1.1.2.1
  let _ := x.1.1.2.2.val
  let _ := x.1.1.2.2.property
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property
  exact congrArg (Sigma.mk x.1) ((IsAlgClosure.equiv K x.1.1.1 x.1.2.1).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ d x _ h
  let _ := x.1.1.2.1
  let _ := x.1.1.2.2.val
  let _ := x.1.1.2.2.property
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property
  exact (congrArg (IsAlgClosure.equiv K x.1.1.1 x.1.2.1).symm h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ d x _
  let _ := x.1.1.2.1
  let _ := x.1.1.2.2.val
  let _ := x.1.1.2.2.property
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property
  exact congrArg (Sigma.mk x.1) ((IsSepClosure.equiv K x.1.1.1 x.1.2.1).symm_apply_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro K _ d x _ h
  let _ := x.1.1.2.1
  let _ := x.1.1.2.2.val
  let _ := x.1.1.2.2.property
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2.val
  let _ := x.1.2.2.2.property
  exact (congrArg (IsSepClosure.equiv K x.1.1.1 x.1.2.1).symm h).trans (map_zero _)⟩

end GapClosureComparisons.Proofs
