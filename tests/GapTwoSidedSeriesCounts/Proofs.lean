import GapTwoSidedSeriesCounts.Article

namespace GapTwoSidedSeriesCounts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,P⟩
  have same (m n : {k : ℕ // k = P.length}) : m.val = n.val := m.property.trans n.property.symm
  apply same⟩

end GapTwoSidedSeriesCounts.Proofs
