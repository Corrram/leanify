import GapImagesOfShortHomotopyEquivalence.Article

namespace GapImagesOfShortHomotopyEquivalence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.c
  let _ := D.p
  let _ := D.s
  exact D.h.homologyMap_congr.trans (CategoryTheory.ShortComplex.homologyMap_id _)⟩

end GapImagesOfShortHomotopyEquivalence.Proofs
