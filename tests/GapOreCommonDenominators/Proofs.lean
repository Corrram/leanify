import GapOreCommonDenominators.Article

namespace GapOreCommonDenominators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, o, x, y, s, t⟩
  exact (OreLocalization.oreDivAddChar' x y s t).2.2.1⟩

end GapOreCommonDenominators.Proofs
