import GapTwoSidedIdealMaps.Article

namespace GapTwoSidedIdealMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,f,I⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,f,J,x⟩
  exact TwoSidedIdeal.mem_comap f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,e,I⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,f,x⟩
  exact TwoSidedIdeal.mem_ker f⟩

end GapTwoSidedIdealMaps.Proofs
