import GapEquivariantLinearActions.Article

namespace GapEquivariantLinearActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,f,⟨h⟩,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,e,⟨h⟩,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,m,a,G,g,ρ,z,x⟩
  rfl⟩

end GapEquivariantLinearActions.Proofs
