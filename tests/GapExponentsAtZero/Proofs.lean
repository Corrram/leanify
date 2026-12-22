import GapExponentsAtZero.Article

namespace GapExponentsAtZero.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d
  split
  · subst d; rfl
  · rename_i h; lift d to Multiplicative G using h; rfl⟩

end GapExponentsAtZero.Proofs
