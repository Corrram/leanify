import GapCompatibleScalars.Article

namespace GapCompatibleScalars.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, h, ⟨k⟩, x, y⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, h, ⟨k⟩, x, y⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, S, h, ⟨k⟩, x, y⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, S, h, ⟨k⟩, x, y⟩
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨R, S, h, x, y⟩
  rfl⟩

end GapCompatibleScalars.Proofs
