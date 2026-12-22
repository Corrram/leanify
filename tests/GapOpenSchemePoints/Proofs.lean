import GapOpenSchemePoints.Article

namespace GapOpenSchemePoints.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, U, ⟨h⟩, p⟩
  exact h.fromSpec_primeIdealOf p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, U, p, h⟩
  exact U.fromSpecStalkOfMem_ι p h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, U, ⟨h⟩⟩
  rfl⟩

end GapOpenSchemePoints.Proofs
