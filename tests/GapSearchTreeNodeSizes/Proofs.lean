import GapSearchTreeNodeSizes.Article

namespace GapSearchTreeNodeSizes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,a⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,l,a,r⟩
  rfl⟩

end GapSearchTreeNodeSizes.Proofs
