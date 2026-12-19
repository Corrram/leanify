import GapHomogeneousSectionMaps.Article

namespace GapHomogeneousSectionMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,f,x,y⟩
  exact map_add _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,f,x,y⟩
  exact map_mul _ _ _⟩

end GapHomogeneousSectionMaps.Proofs
