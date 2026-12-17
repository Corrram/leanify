import GapIntegerFractionData.Article

namespace GapIntegerFractionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro a b x p rfl ⟨rfl,rfl⟩
  exact Int.floor_add_fract x⟩

end GapIntegerFractionData.Proofs
