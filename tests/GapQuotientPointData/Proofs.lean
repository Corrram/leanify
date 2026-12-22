import GapQuotientPointData.Article

namespace GapQuotientPointData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X Y f g x y z p ⟨rfl, rfl⟩ rfl rfl h
  exact h.trans (Function.Coequalizer.condition p.1 p.2.1 x)⟩

end GapQuotientPointData.Proofs
