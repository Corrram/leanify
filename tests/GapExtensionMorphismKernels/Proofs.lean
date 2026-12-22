import GapExtensionMorphismKernels.Article

namespace GapExtensionMorphismKernels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P Q f _ x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P Q f _
  exact congrArg (fun y => (⟨f.1,f.2.1,y⟩ : ExtensionMorphData R A)) (Algebra.Extension.Hom.comp_id f.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ P Q f _
  rfl⟩

end GapExtensionMorphismKernels.Proofs
