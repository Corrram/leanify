import GapLexicographicTransport.Article

namespace GapLexicographicTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, U, V, r, s, t, w, f, g⟩
  rfl⟩

end GapLexicographicTransport.Proofs
