import GapExtensionDifferences.Article

namespace GapExtensionDifferences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _
  exact congrArg (fun y => (⟨x.2.1,y⟩ : ExtensionCotangentData R A)) (Algebra.Extension.Hom.sub_one_tmul x.2.2.1 x.2.2.2.1 x.2.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P x _
  exact congrArg (fun y => (⟨x.1,y⟩ : ExtensionFirstData R A)) ((Algebra.Extension.H1Cotangent.equiv x.2.2.1 x.2.2.2.1).symm_apply_apply x.2.2.2.2)⟩

end GapExtensionDifferences.Proofs
