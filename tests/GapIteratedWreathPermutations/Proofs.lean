import GapIteratedWreathPermutations.Article

namespace GapIteratedWreathPermutations.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,n,x,y⟩
  exact map_mul (iteratedWreathToPermHom G n) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,⟨h⟩,n,A,i,u,G,g,j,v,P,x⟩
  exact (Sylow.mulEquivIteratedWreathProduct p n A u.down G v.down P).symm_apply_apply x⟩

end GapIteratedWreathPermutations.Proofs
