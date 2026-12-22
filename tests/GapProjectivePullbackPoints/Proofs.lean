import GapProjectivePullbackPoints.Article

namespace GapProjectivePullbackPoints.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, G, H, g, h, f, ⟨hf⟩, p⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, G, H, g, h, f, ⟨hf⟩, p⟩
  rfl⟩

end GapProjectivePullbackPoints.Proofs
