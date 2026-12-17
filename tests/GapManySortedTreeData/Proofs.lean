import GapManySortedTreeData.Article

namespace GapManySortedTreeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro a t rfl
  exact congrArg (fun x => (⟨a.1,a.2.1,a.2.2.1,x⟩ : SortedInductiveLayer)) (a.2.1.wDest'_wMk' a.2.2.2)⟩

end GapManySortedTreeData.Proofs
