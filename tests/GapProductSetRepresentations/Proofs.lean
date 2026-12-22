import GapProductSetRepresentations.Article

namespace GapProductSetRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,s,t,x,y⟩
  rfl⟩

end GapProductSetRepresentations.Proofs
