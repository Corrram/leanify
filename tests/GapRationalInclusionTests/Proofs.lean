import GapRationalInclusionTests.Article

namespace GapRationalInclusionTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b⟩
  rfl⟩

end GapRationalInclusionTests.Proofs
