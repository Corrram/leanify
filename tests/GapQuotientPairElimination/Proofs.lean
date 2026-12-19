import GapQuotientPairElimination.Article

namespace GapQuotientPairElimination.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨r,x,y,f⟩
  exact Subsingleton.elim _ _⟩

end GapQuotientPairElimination.Proofs
