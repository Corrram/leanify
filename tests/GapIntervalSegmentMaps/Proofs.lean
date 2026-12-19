import GapIntervalSegmentMaps.Article

namespace GapIntervalSegmentMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,i,j⟩
  intro h x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,i,j⟩
  intro h x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,f⟩
  intro x
  exact f.orderIsoIio.symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L,l,f⟩
  intro x
  rfl⟩

end GapIntervalSegmentMaps.Proofs
