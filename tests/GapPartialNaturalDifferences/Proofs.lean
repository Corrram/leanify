import GapPartialNaturalDifferences.Article

namespace GapPartialNaturalDifferences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b⟩
  exact Nat.psub'_eq_psub a b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,b⟩
  cases a <;> rfl⟩

end GapPartialNaturalDifferences.Proofs
