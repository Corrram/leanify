import GapValuationRingInclusions.Article

namespace GapValuationRingInclusions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,R,S,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,R,S,h,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,R,S,h⟩
  let := k
  exact R.ofPrime_idealOfLE S h.down⟩

end GapValuationRingInclusions.Proofs
