import GapSortedQuotientCofixData.Article

namespace GapSortedQuotientCofixData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,F,q,X,x⟩ p rfl
  exact congrArg (fun y => (⟨n,F,q,X,y⟩ : ParametricCotree)) (@MvQPF.Cofix.abs_repr n F q X x)⟩

end GapSortedQuotientCofixData.Proofs
