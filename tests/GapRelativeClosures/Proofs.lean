import GapRelativeClosures.Article

namespace GapRelativeClosures.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ u x _
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  exact congrArg (Sigma.mk x.1) ((algebraicClosure.algEquivOfAlgEquiv x.1.2.2.2).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ u x _ h
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  exact (congrArg (AlgEquiv.algebraicClosure x.1.2.2.2).symm h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ L _ _ u x _
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  exact congrArg (Sigma.mk x.1) ((separableClosure.algEquivOfAlgEquiv x.1.2.2.2).symm_apply_apply x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro K _ L _ _ u x _ h
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  exact (congrArg (AlgEquiv.separableClosure x.1.2.2.2).symm h).trans (map_zero _)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro K _ L _ _ u x _
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  exact congrArg (Sigma.mk x.1) ((perfectClosure.algEquivOfAlgEquiv x.1.2.2.2).symm_apply_apply x.2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro K _ L _ _ u x _ h
  let _ := x.1.2.1
  let _ := x.1.2.2.1
  exact (congrArg (AlgEquiv.perfectClosure x.1.2.2.2).symm h).trans (map_zero _)⟩

end GapRelativeClosures.Proofs
