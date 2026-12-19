import GapSubmoduleScalarChanges.Article

namespace GapSubmoduleScalarChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d
  exact congrArg (Sigma.mk d) (Submodule.restrictScalars_localized' (Localization d.2.1) d.2.1 (LocalizedModule.mkLinearMap d.2.1 d.1) d.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ d x _ h
  exact congrArg (fun N => Submodule.restrictScalars R N) h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x h
  let _ : IsLocalizedModule (Submonoid.powers x.2.2.2) x.2.2.1 := h
  exact IsLocalizedModule.surj (Submonoid.powers x.2.2.2) x.2.2.1⟩

end GapSubmoduleScalarChanges.Proofs
