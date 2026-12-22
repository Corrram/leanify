import GapLocalizedPresentationClasses.Article

namespace GapLocalizedPresentationClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ G x _
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : LocalizationCompositeClass R A)) (Algebra.Generators.cotangentCompAwaySec_apply x.2.1 x.1.2 x.2.2.val)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ G x _
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : LocalizationCompositeClass R A)) (Algebra.Generators.cotangentCompLocalizationAwayEquiv_symm_inr x.2.1 x.1.2 x.2.2.property)⟩

end GapLocalizedPresentationClasses.Proofs
