import GapBoundaryLifts.Article

namespace GapBoundaryLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G, A, a, x, ⟨h⟩⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G, A, a, x, ⟨h⟩⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G, A, a, x, ⟨h⟩⟩
  rfl⟩

end GapBoundaryLifts.Proofs
