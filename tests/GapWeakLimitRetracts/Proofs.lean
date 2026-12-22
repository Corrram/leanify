import GapWeakLimitRetracts.Article

namespace GapWeakLimitRetracts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,a,d,h,k⟩
  exact (IsWeakLimit.retractOfIsLimit h k).retract⟩

end GapWeakLimitRetracts.Proofs
