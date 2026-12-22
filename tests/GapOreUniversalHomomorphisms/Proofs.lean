import GapOreUniversalHomomorphisms.Article

namespace GapOreUniversalHomomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,U,x,y⟩
  exact map_add (OreLocalization.numeratorRingHom (S := U)) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,U,S,s,f,g,⟨h⟩,x⟩
  exact OreLocalization.universalHom_commutes f g h⟩

end GapOreUniversalHomomorphisms.Proofs
