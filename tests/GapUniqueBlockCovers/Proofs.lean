import GapUniqueBlockCovers.Article

namespace GapUniqueBlockCovers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,s,P⟩
  classical
  intro h u e
  rfl⟩

end GapUniqueBlockCovers.Proofs
