import GapExplicitPartialInverses.Article

namespace GapExplicitPartialInverses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,f,g,h⟩
  intro a b h₁
  exact (h.down a b).2 h₁⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,e,s⟩
  exact e.injective.bijOn_image⟩

end GapExplicitPartialInverses.Proofs
