import GapPresburgerSums.Article

namespace GapPresburgerSums.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,f,v⟩
  exact presburger.realize_sum⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s,S⟩
  let _ := s
  exact DirectLimit.rangeLiftInclusion S⟩

end GapPresburgerSums.Proofs
