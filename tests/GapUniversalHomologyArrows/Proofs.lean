import GapUniversalHomologyArrows.Article

namespace GapUniversalHomologyArrows.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [CategoryTheory.ShortComplex.LeftHomologyData.π_descH]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [CategoryTheory.ShortComplex.RightHomologyData.liftH_ι]⟩

end GapUniversalHomologyArrows.Proofs
