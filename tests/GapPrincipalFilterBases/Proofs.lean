import GapPrincipalFilterBases.Article

namespace GapPrincipalFilterBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,s⟩
  rfl⟩

end GapPrincipalFilterBases.Proofs
