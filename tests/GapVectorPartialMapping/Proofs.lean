import GapVectorPartialMapping.Article

namespace GapVectorPartialMapping.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro o
  cases o <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,v,h⟩
  rfl⟩

end GapVectorPartialMapping.Proofs
