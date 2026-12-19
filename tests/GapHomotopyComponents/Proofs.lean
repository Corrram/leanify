import GapHomotopyComponents.Article

namespace GapHomotopyComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X, Y, f, g, h, i⟩
  exact ⟨h.sub_eq_nullHomotopicMap, rfl⟩⟩

end GapHomotopyComponents.Proofs
