import GapTypeVectorData.Article

namespace GapTypeVectorData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X f rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro f X Y ⟨rfl,rfl⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro x P X ⟨rfl,rfl⟩
  rfl⟩

end GapTypeVectorData.Proofs
