import GapPerfectClosureMaps.Article

namespace GapPerfectClosureMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d x _
  let _ := x.1.2.property
  let _ := x.1.2.val.1.2.property.1
  let _ := x.1.2.val.1.2.property.2.1
  let _ := x.1.2.val.1.2.property.2.2
  let _ := x.1.2.val.2.2.property.1
  let _ := x.1.2.val.2.2.property.2.1
  let _ := x.1.2.val.2.2.property.2.2
  exact congrArg (Sigma.mk x.1) ((IsPerfectClosure.equiv x.1.2.val.1.2.val x.1.2.val.2.2.val x.1.1).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _ h
  let _ := x.1.2.property
  let _ := x.1.2.val.1.2.property.1
  let _ := x.1.2.val.1.2.property.2.1
  let _ := x.1.2.val.1.2.property.2.2
  let _ := x.1.2.val.2.2.property.1
  let _ := x.1.2.val.2.2.property.2.1
  let _ := x.1.2.val.2.2.property.2.2
  exact (congrArg (IsPerfectClosure.equiv x.1.2.val.1.2.val x.1.2.val.2.2.val x.1.1).symm h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ d x _
  let _ := x.1.2.property
  let _ := x.1.2.val.1.2.property.1
  let _ := x.1.2.val.1.2.property.2.1
  let _ := x.1.2.val.1.2.property.2.2
  let _ := x.1.2.val.2.2.property.1
  let _ := x.1.2.val.2.2.property.2.1
  let _ := x.1.2.val.2.2.property.2.2
  exact congrArg (Sigma.mk x.1) ((PerfectRing.liftEquiv x.1.2.val.2.1 x.1.2.val.1.2.val x.1.1).symm_apply_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ d x _
  let _ := x.1.2.property
  let _ := x.1.2.val.1.2.property.1
  let _ := x.1.2.val.1.2.property.2.1
  let _ := x.1.2.val.1.2.property.2.2
  let _ := x.1.2.val.2.2.property.1
  let _ := x.1.2.val.2.2.property.2.1
  let _ := x.1.2.val.2.2.property.2.2
  exact congrArg (Sigma.mk x.1) ((PerfectRing.liftEquiv x.1.2.val.2.1 x.1.2.val.1.2.val x.1.1).apply_symm_apply x.2)⟩

end GapPerfectClosureMaps.Proofs
