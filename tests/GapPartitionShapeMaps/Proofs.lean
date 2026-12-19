import GapPartitionShapeMaps.Article

namespace GapPartitionShapeMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,A,B,a,b,e,s⟩
  let := a
  let := b
  exact Nat.Partition.ofSym_map e s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,A,B,a,b,e,p,s⟩
  let := a
  let := b
  exact (Nat.Partition.ofSymShapeEquiv p e).symm_apply_apply s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,i,h,k,p⟩
  exact (Nat.Partition.partitionWithPartEquiv h.down k.down).symm_apply_apply p⟩

end GapPartitionShapeMaps.Proofs
