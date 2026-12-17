import GapStackInterfaceData.Article

namespace GapStackInterfaceData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro m w c ⟨rfl,rfl⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro m w c ⟨rfl,rfl⟩
  rfl⟩

end GapStackInterfaceData.Proofs
