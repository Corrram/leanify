import GapLieBaseChangeSums.Article

namespace GapLieBaseChangeSums.Proofs
open Leanify.Types
open LieAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,L,l,a,A,b,c,x,y⟩
  exact map_add (Lie.Derivation.ofDerivation L) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,L,l,a,A,b,c,x,y⟩
  exact map_add (Lie.Derivation.ofLieDerivation A) x y⟩

end GapLieBaseChangeSums.Proofs
