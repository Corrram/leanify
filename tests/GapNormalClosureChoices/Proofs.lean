import GapNormalClosureChoices.Article

namespace GapNormalClosureChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ L _ _ b x _
  let d := x.1
  let X := d.val.1
  let Y := d.val.2
  let _ := X.2.1
  let _ := X.2.2.val
  let _ := X.2.2.property
  let _ := Y.2.1
  let _ := Y.2.2.val
  let _ := Y.2.2.property
  exact congrArg (Sigma.mk d) ((IsNormalClosure.equiv (F := F) (K := L) (L := X.1) (L' := Y.1)).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ L _ _ b x _ h
  let d := x.1
  let X := d.val.1
  let Y := d.val.2
  let _ := X.2.1
  let _ := X.2.2.val
  let _ := X.2.2.property
  let _ := Y.2.1
  let _ := Y.2.2.val
  let _ := Y.2.2.property
  exact (congrArg (IsNormalClosure.equiv (F := F) (K := L) (L := X.1) (L' := Y.1)).symm h).trans (map_zero _)⟩

end GapNormalClosureChoices.Proofs
