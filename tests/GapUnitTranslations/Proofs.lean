import GapUnitTranslations.Article

namespace GapUnitTranslations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ u
  exact Units.mulLeft_symm u⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ u
  exact Units.mulRight_symm u⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ f
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ u
  exact AddUnits.addLeft_symm u⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ u
  exact AddUnits.addRight_symm u⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro M _ f
  rfl⟩

end GapUnitTranslations.Proofs
