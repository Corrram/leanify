import GapMaximalTheoryExtensions.Article

namespace GapMaximalTheoryExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,T,A,U,h,m⟩
  rfl⟩

end GapMaximalTheoryExtensions.Proofs
