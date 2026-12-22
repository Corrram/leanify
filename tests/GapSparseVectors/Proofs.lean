import GapSparseVectors.Article

namespace GapSparseVectors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,t⟩
  simp [Finsupp.cons_tail]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,y,s⟩
  simp [Finsupp.tail_cons]⟩

end GapSparseVectors.Proofs
