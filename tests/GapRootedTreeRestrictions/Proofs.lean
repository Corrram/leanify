import GapRootedTreeRestrictions.Article

namespace GapRootedTreeRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro t
  exact t.subtrees_disjoint⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨t,v⟩
  classical
  exact ⟨t.mem_subtreeOf, rfl⟩⟩

end GapRootedTreeRestrictions.Proofs
