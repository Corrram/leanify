import GapHomotopyCompositionDiagrams.Article

namespace GapHomotopyCompositionDiagrams.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [Homotopy.compLeftId, Homotopy.trans, Homotopy.ofEq, add_zero]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [Homotopy.compRightId, Homotopy.trans, Homotopy.ofEq, add_zero]⟩

end GapHomotopyCompositionDiagrams.Proofs
