import GapModuleLocalizationMaps.Article

namespace GapModuleLocalizationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ d x _
  let _ := x.1.2.2.property
  exact congrArg (Sigma.mk x.1) ((IsLocalizedModule.iso x.1.1 x.1.2.2.val).apply_symm_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ d x _
  let _ := x.1.2.2.property
  intro h
  exact h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ M _ _ d x
  let _ := d.2.2.property
  exact congrArg (Sigma.mk d) (IsLocalizedModule.mk'_one d.1 d.2.2.val x)⟩

end GapModuleLocalizationMaps.Proofs
