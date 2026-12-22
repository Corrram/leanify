import GapListProgramControl.Article

namespace GapListProgramControl.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,g,k,v⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,g,k,v⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨f,k,v⟩
  rfl⟩

end GapListProgramControl.Proofs
