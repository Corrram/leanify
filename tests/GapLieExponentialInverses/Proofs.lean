import GapLieExponentialInverses.Article

namespace GapLieExponentialInverses.Proofs
open Leanify.Types
open LieAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,L,l,a,i,D,h,x⟩
  exact (LieDerivation.exp D h.down).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,L,l,a,D,x,y⟩
  exact map_add D x y⟩

end GapLieExponentialInverses.Proofs
