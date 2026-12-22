import GapGraphEndSections.Article

namespace GapGraphEndSections.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,s,K,L,h⟩
  exact s.property h⟩

end GapGraphEndSections.Proofs
