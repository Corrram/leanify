import GapSparseRestrictions.Article

namespace GapSparseRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,p,f⟩
  congr 2
  ext i
  rfl⟩

end GapSparseRestrictions.Proofs
