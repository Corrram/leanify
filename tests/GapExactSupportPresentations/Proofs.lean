import GapExactSupportPresentations.Article

namespace GapExactSupportPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,z,s,f,h⟩
  intro a
  exact (not_congr (h.down a)).trans not_not⟩

end GapExactSupportPresentations.Proofs
