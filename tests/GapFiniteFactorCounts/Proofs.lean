import GapFiniteFactorCounts.Article

namespace GapFiniteFactorCounts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,p,s⟩
  rfl⟩

end GapFiniteFactorCounts.Proofs
