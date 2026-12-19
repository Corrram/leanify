import GapHomogeneousMembership.Article

namespace GapHomogeneousMembership.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, G, d, P, ⟨h⟩, x⟩
  exact Submodule.IsHomogeneous.mem_iff G h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, a, G, g, I⟩
  exact Ideal.homogeneousCore'_le _ _⟩

end GapHomogeneousMembership.Proofs
