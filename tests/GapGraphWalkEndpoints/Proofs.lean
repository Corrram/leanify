import GapGraphWalkEndpoints.Article

namespace GapGraphWalkEndpoints.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,i,j,p,h⟩
  cases p with
  | nil => exact False.elim (h.down .nil)
  | cons => rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,s,G,x⟩
  rfl⟩

end GapGraphWalkEndpoints.Proofs
