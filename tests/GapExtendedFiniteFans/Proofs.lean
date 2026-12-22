import GapExtendedFiniteFans.Article

namespace GapExtendedFiniteFans.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,n,F,a,d⟩
  rfl⟩

end GapExtendedFiniteFans.Proofs
