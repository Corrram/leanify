import GapVectorHeadSums.Article

namespace GapVectorHeadSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro a
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,b⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨a,b,c⟩
  exact ⟨rfl,rfl⟩⟩

end GapVectorHeadSums.Proofs
