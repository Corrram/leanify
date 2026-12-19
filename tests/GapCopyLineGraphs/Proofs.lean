import GapCopyLineGraphs.Article

namespace GapCopyLineGraphs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, G, H, f, e⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, Y, G, H, f, e⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, G, H, ⟨h⟩, x⟩
  rfl⟩

end GapCopyLineGraphs.Proofs
