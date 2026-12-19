import GapPartitionMultiplicities.Article

namespace GapPartitionMultiplicities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,l,h,i,p⟩
  exact Nat.Partition.count_ofSums_of_ne_zero h.down p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro l
  exact (Nat.Partition.ofMultiset l).parts_sum⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,p,q⟩
  exact fun h => Nat.Partition.toFinsuppAntidiag_injective n h⟩

end GapPartitionMultiplicities.Proofs
