import GapEquivalencePointsData.Article

namespace GapEquivalencePointsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,e,x⟩
  exact congrArg (fun z => (⟨X,Y,e,z⟩ : TotalSourceElement)) (e.left_inv x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,e,y⟩
  refine congrArg (fun z => (⟨X,Y,e,z⟩ : PartialTargetElement)) (Subtype.ext ?_)
  exact e.right_inv y.property⟩

end GapEquivalencePointsData.Proofs
