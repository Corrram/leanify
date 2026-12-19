import GapInflationRestriction.Article

namespace GapInflationRestriction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, S, ⟨h⟩, V⟩
  exact groupCohomology.H1InfRes_exact V S⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, S, ⟨h⟩, V, n⟩
  exact (groupCohomology.HInfRes V S (n+1)).zero⟩

end GapInflationRestriction.Proofs
