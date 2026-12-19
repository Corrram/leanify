import GapPreservedMultiforks.Article

namespace GapPreservedMultiforks.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,D,a,F,h,⟨k⟩⟩
  exact IsLimit.lift_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,D,a,F,h,⟨k⟩⟩
  exact IsColimit.desc_self _⟩

end GapPreservedMultiforks.Proofs
