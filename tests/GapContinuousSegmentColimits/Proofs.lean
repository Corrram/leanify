import GapContinuousSegmentColimits.Article

namespace GapContinuousSegmentColimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,⟨w⟩,A,a,f,h⟩
  exact IsColimit.desc_self _⟩

end GapContinuousSegmentColimits.Proofs
