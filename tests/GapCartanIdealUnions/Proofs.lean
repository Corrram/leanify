import GapCartanIdealUnions.Article

namespace GapCartanIdealUnions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ _ L _ _ x
  rfl⟩

end GapCartanIdealUnions.Proofs
