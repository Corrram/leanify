import GapSingleCoordinateActions.Article

namespace GapSingleCoordinateActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨i,r,x⟩
  exact map_smul _ r x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,⟨i,h⟩⟩
  exact Nat.lt_succ_self _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨r,s,⟨a,h⟩⟩
  rfl⟩

end GapSingleCoordinateActions.Proofs
