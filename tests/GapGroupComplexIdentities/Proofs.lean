import GapGroupComplexIdentities.Article

namespace GapGroupComplexIdentities.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, V⟩
  exact groupHomology.chainsMap_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, V⟩
  exact groupCohomology.cochainsMap_id⟩

end GapGroupComplexIdentities.Proofs
