import GapQuotientFixedPointData.Article

namespace GapQuotientFixedPointData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨F,q,x⟩ p rfl
  exact congrArg (fun y => (⟨F,q,y⟩ : QuotientInductive)) (@QPF.Fix.mk_dest F q x)⟩

end GapQuotientFixedPointData.Proofs
