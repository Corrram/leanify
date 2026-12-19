import GapLocalizationComparison.Article

namespace GapLocalizationComparison.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ d x _
  let _ := x.1.2.2.2.1.property
  let _ := x.1.2.2.2.2.property
  exact congrArg (Sigma.mk x.1) ((IsLocalizedModule.linearEquiv x.1.1 x.1.2.2.2.1.val x.1.2.2.2.2.val).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ d φ x _ h
  let _ := x.1.2.2.2.1.property
  let _ := x.1.2.2.2.2.property
  exact (congrArg (IsLocalizedModule.map x.1.1 x.1.2.2.2.1.val x.1.2.2.2.2.val φ) h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ M _ _ d x
  let _ := d.2.2.2.2.1.property
  let _ := d.2.2.2.2.2.property
  exact congrArg (Sigma.mk d) (IsLocalizedModule.liftOfLE_apply d.1 d.2.1.val d.2.1.property d.2.2.2.2.1.val d.2.2.2.2.2.val x)⟩

end GapLocalizationComparison.Proofs
