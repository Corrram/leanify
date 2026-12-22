import GapPresheafSectionDiagrams.Article

namespace GapPresheafSectionDiagrams.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ D
  exact congrArg (Sigma.mk D) (PresheafOfModules.sections_property (PresheafOfModules.sectionsMap D.g (PresheafOfModules.unitHomEquiv D.M D.f)) D.i)⟩

end GapPresheafSectionDiagrams.Proofs
