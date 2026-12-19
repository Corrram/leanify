import GapFiniteGaloisTowerRestrictions.Article

namespace GapFiniteGaloisTowerRestrictions.Proofs
open Leanify.Types
open Polynomial CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,L,l,b,X⟩
  exact finGaloisGroupMap.map_id X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,f,g,⟨h⟩,x,y⟩
  exact map_mul _ x y⟩

end GapFiniteGaloisTowerRestrictions.Proofs
