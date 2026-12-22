import GapStackEmulatorData.Article

namespace GapStackEmulatorData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro m a s ⟨rfl,rfl⟩
  rfl⟩

end GapStackEmulatorData.Proofs
