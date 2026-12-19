import GapReversedComplexDegrees.Article

namespace GapReversedComplexDegrees.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro n
  exact neg_neg n⟩

end GapReversedComplexDegrees.Proofs
