import GapSegmentOrderComparisons.Article

namespace GapSegmentOrderComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,r,B,s,f⟩
  intro w g x
  exact (InitialSeg.antisymm f g).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,B,s,f⟩
  intro w h x
  exact f.toPrincipalSeg_apply h x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,r,B,s⟩
  intro x
  rfl⟩

end GapSegmentOrderComparisons.Proofs
