import GapExtensionLocalizationSections.Article

namespace GapExtensionLocalizationSections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : LocalizedQuotientElement R A)) ((Algebra.Extension.localization (S' := Localization x.2.1) x.2.1 x.1).algebraMap_σ x.2.2)⟩

end GapExtensionLocalizationSections.Proofs
