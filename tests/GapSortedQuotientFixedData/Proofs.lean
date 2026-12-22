import GapSortedQuotientFixedData.Article

namespace GapSortedQuotientFixedData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,F,q,X,x⟩ p rfl
  exact congrArg (fun y => (⟨n,F,q,X,y⟩ : SortedQuotientTree)) (@MvQPF.Fix.mk_dest n F q X x)⟩

end GapSortedQuotientFixedData.Proofs
