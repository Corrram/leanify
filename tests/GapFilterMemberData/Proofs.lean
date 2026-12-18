import GapFilterMemberData.Article

namespace GapFilterMemberData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X ⟨I,F,i⟩ A h B k x hx
  exact (k x).mpr (F.inf_le_left i F.pt ((h x).mp hx))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X ⟨I,F,i⟩ A h B k x hx
  exact (k x).mpr (F.inf_le_right i F.pt ((h x).mp hx))⟩

end GapFilterMemberData.Proofs
