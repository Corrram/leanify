import GapMulticoforkPushoutLegs.Article

namespace GapMulticoforkPushoutLegs.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,a,I,⟨h⟩,⟨k⟩,s⟩
  exact Multicofork.IsColimit.isPushout.multicofork_π_eq_inl (I := I) h k s⟩

end GapMulticoforkPushoutLegs.Proofs
