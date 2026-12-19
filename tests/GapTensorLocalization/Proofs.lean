import GapTensorLocalization.Article

namespace GapTensorLocalization.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M t _
  let d := t.1
  let _ := d.2.2.val
  let _ := d.2.2.property
  exact congrArg (Sigma.mk t.1) ((IsLocalization.moduleTensorEquiv d.1 (Localization d.1) (Localization d.1) d.2.1).apply_symm_apply t.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M t _
  let d := t.1
  let _ := d.2.2.val
  let _ := d.2.2.property
  exact congrArg (Sigma.mk t.1) ((IsLocalization.moduleLid d.1 (Localization d.1) d.2.1).symm_apply_apply t.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ M t _
  let d := t.1
  let _ := d.2.2.val
  let _ := d.2.2.property
  intro h
  exact (congrArg (IsLocalization.moduleLid d.1 (Localization d.1) d.2.1) h).trans (map_zero _)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ M t _
  let d := t.1
  let _ := d.2.2.val
  let _ := d.2.2.property
  exact congrArg (Sigma.mk t.1) ((IsLocalization.algebraTensorEquiv d.1 (Localization d.1) (Localization d.1) d.2.1).apply_symm_apply t.2)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ M t _
  let d := t.1
  let _ := d.2.2.val
  let _ := d.2.2.property
  exact congrArg (Sigma.mk t.1) ((IsLocalization.algebraLid d.1 (Localization d.1) d.2.1).symm_apply_apply t.2)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ M t _
  let d := t.1
  let _ := d.2.2.val
  let _ := d.2.2.property
  intro h
  exact (congrArg (IsLocalization.algebraLid d.1 (Localization d.1) d.2.1) h).trans (map_zero _)⟩

end GapTensorLocalization.Proofs
