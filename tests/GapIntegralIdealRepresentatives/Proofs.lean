import GapIntegralIdealRepresentatives.Article

namespace GapIntegralIdealRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨h⟩,I,hI⟩
  exact ClassGroup.integralRep_mem_nonZeroDivisors hI⟩

end GapIntegralIdealRepresentatives.Proofs
