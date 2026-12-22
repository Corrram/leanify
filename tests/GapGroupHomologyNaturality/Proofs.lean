import GapGroupHomologyNaturality.Article

namespace GapGroupHomologyNaturality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, H, f, A, B, φ, n⟩
  exact groupHomology.π_map f φ n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, H, f, A, B, φ, n⟩
  exact groupCohomology.π_map f φ n⟩

end GapGroupHomologyNaturality.Proofs
