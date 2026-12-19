import GapRingComapRanges.Article

namespace GapRingComapRanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,f,c,x⟩
  exact (c.comapQuotientEquivRange f rfl).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,f,c,x⟩
  exact (c.comapQuotientEquivRangeS f rfl).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,S,f,c,h,y⟩
  exact (c.comapQuotientEquivOfSurj f h.down rfl).apply_symm_apply y⟩

end GapRingComapRanges.Proofs
