import GapEquivariantHomomorphismConversions.Article

namespace GapEquivariantHomomorphismConversions.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M,m,R,r,a,f,x,y⟩
  exact map_mul (MulDistribMulActionSemiHomClass.toMulDistribMulActionHom f) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨M,m,R,r,a,f,x,y⟩
  exact map_add (DistribMulActionSemiHomClass.toDistribMulActionHom f) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨M,m,R,r,a,f,x,y⟩
  exact map_mul (MulSemiringActionHomClass.toMulSemiringActionHom f) x y⟩

end GapEquivariantHomomorphismConversions.Proofs
