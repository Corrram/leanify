import GapHomogeneousHeights.Article

namespace GapHomogeneousHeights.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, I, J, k, h, i, j, n, p, x, ⟨t⟩⟩
  exact Height.mulHeight_eval_le t.1 x⟩

end GapHomogeneousHeights.Proofs
