import GapOrderedExponentData.Article

namespace GapOrderedExponentData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X a m b rfl
  exact m.toSyn.symm_apply_apply a⟩

end GapOrderedExponentData.Proofs
