import GapFamilyQuotientData.Article

namespace GapFamilyQuotientData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,F,R,X,t⟩
  exact congrArg (fun y => (⟨n,F,@R,X,y⟩ : FamilyQuotientClass)) (Quot.sound t.2)⟩

end GapFamilyQuotientData.Proofs
