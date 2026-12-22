import GapEquivariantSemiringInverses.Article

namespace GapEquivariantSemiringInverses.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M,m,R,r,a,f,g,h,k,x⟩
  exact h.down x⟩

end GapEquivariantSemiringInverses.Proofs
