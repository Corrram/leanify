import GapFiberStructuredArrows.Article

namespace GapFiberStructuredArrows.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,G,d,x,a⟩
  rfl⟩

end GapFiberStructuredArrows.Proofs
