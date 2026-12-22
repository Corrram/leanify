import GapFractionalIdealCopies.Article

namespace GapFractionalIdealCopies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨h⟩,I,s,hs⟩
  subst s
  rfl⟩

end GapFractionalIdealCopies.Proofs
