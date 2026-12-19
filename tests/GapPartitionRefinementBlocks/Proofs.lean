import GapPartitionRefinementBlocks.Article

namespace GapPartitionRefinementBlocks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,x,P⟩
  classical
  intro Q z
  exact Finpartition.mem_bind⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,x,P⟩
  classical
  intro Q
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,x,P⟩
  classical
  intro e
  exact ⟨rfl,rfl⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L,l,x,P⟩
  classical
  intro s h
  exact ⟨rfl,rfl⟩⟩

end GapPartitionRefinementBlocks.Proofs
