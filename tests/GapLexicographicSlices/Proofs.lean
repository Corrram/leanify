import GapLexicographicSlices.Article

namespace GapLexicographicSlices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, Y, r, s, ⟨a,b⟩, h, k⟩
  rfl⟩

end GapLexicographicSlices.Proofs
