import GapPointedAlphabetData.Article

namespace GapPointedAlphabetData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X p f hf x hx
  subst x
  exact (hf _).trans (@Turing.PointedMap.map_pt' X X ⟨p.1⟩ ⟨p.2.1⟩ p.2.2)⟩

end GapPointedAlphabetData.Proofs
