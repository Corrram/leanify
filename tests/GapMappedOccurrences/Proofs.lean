import GapMappedOccurrences.Article

namespace GapMappedOccurrences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,f,v⟩
  exact Multiset.mapEquiv_apply s f v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨r,s⟩
  exact (Setoid.Partition.orderIso ℕ).le_iff_le⟩

end GapMappedOccurrences.Proofs
