import GapEquivariantHomActions.Article

namespace GapEquivariantHomActions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,t,M,r,X,Y,Z,s,u,f,⟨h⟩,m,x⟩
  exact (IsModHom.mulActionHom (M := M) f Z).map_smul' m x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,t,M,r,X,Y,Z,s,u,f,⟨h⟩,m,x⟩
  exact (IsAddModHom.addActionHom (M := M) f Z).map_vadd' m x⟩

end GapEquivariantHomActions.Proofs
