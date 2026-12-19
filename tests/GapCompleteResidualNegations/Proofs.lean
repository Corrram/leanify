import GapCompleteResidualNegations.Article

namespace GapCompleteResidualNegations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,x⟩
  exact himp_bot x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h,x⟩
  exact top_sdiff' x⟩

end GapCompleteResidualNegations.Proofs
