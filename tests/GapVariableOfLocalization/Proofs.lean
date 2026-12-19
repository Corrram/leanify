import GapVariableOfLocalization.Article

namespace GapVariableOfLocalization.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ G x _
  exact congrArg (fun y => (⟨x.1,x.2,y⟩ : LocalizedInfinitesimalValue R A)) (Algebra.Generators.compLocalizationAwayAlgHom_X_inl (T := Localization.Away x.2) x.2 x.1.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ r
  exact congrArg (fun y => (⟨r,y⟩ : AwayClassData R)) (Algebra.PreSubmersivePresentation.localizationAway_jacobian (S := Localization.Away r) r)⟩

end GapVariableOfLocalization.Proofs
