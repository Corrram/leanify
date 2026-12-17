import GapDependentSupportData.Article

namespace GapDependentSupportData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X ⟨F,z,f⟩
  exact @DFinsupp.finite_support X F z f⟩

end GapDependentSupportData.Proofs
