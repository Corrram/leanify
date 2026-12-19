import GapLineColourings.Article

namespace GapLineColourings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, I, K, l, f, C⟩ ⟨c, h⟩
  refine ⟨c, fun a => ?_⟩
  exact (congrArg C (Combinatorics.Line.map_apply f l a)).symm.trans (h (f a))⟩

end GapLineColourings.Proofs
