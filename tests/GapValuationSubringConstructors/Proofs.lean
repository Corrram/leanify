import GapValuationSubringConstructors.Article

namespace GapValuationSubringConstructors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,R,h⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,R,S,h⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,R⟩
  let := k
  exact R.isMax_toLocalSubring⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨K,k,L,l,f,R,x⟩
  rfl⟩

end GapValuationSubringConstructors.Proofs
