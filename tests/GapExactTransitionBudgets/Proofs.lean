import GapExactTransitionBudgets.Article

namespace GapExactTransitionBudgets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,f,a,m,n,h⟩
  rfl⟩

end GapExactTransitionBudgets.Proofs
