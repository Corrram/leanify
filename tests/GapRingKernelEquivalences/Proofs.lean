import GapRingKernelEquivalences.Article

namespace GapRingKernelEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,f,x⟩
  exact (RingCon.quotientKerEquivRange f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,f,x⟩
  exact (RingCon.quotientKerEquivRangeS f).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,S,f,h,y⟩
  exact (RingCon.quotientKerEquivOfSurjective f h.down).apply_symm_apply y⟩

end GapRingKernelEquivalences.Proofs
