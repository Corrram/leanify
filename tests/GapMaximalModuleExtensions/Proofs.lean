import GapMaximalModuleExtensions.Article

namespace GapMaximalModuleExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D
  let y := D.2.2.2
  let _ : Fact (Function.Injective y.1.val) := ⟨y.1.property⟩
  exact congrArg (fun z => (⟨D,z⟩ : MaximalExtensionResult R)) ((Module.Baer.extensionOfMax y.1.val y.2.1).is_extension y.2.2).symm⟩

end GapMaximalModuleExtensions.Proofs
