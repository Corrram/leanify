import GapIdealImageChoices.Article

namespace GapIdealImageChoices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,f,⟨h⟩,x⟩
  exact ((Ideal.giMapComap f h).choice_eq _ _).trans ((Ideal.giMapComap f h).l_u_eq x)⟩

end GapIdealImageChoices.Proofs
