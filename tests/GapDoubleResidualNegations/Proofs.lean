import GapDoubleResidualNegations.Article

namespace GapDoubleResidualNegations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,x⟩
  exact Prod.ext (himp_bot x) (top_sdiff' x)⟩

end GapDoubleResidualNegations.Proofs
