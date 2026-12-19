import GapDifferentIdeals.Article

namespace GapDifferentIdeals.Proofs
open Leanify.Types
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, h, ⟨da⟩, ⟨db⟩, ⟨tf⟩, ⟨ca⟩, ⟨hf⟩, ⟨hs⟩⟩
  exact differentIdeal_ne_bot⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, h, ⟨da⟩, ⟨db⟩, ⟨tf⟩, ⟨ca⟩, ⟨hf⟩, ⟨hs⟩, I⟩
  exact Submodule.le_traceDual_traceDual⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, B, h, ⟨da⟩, ⟨db⟩, ⟨tf⟩, ⟨ca⟩, ⟨hf⟩, ⟨hs⟩, I⟩
  exact FractionalIdeal.dual_dual A (FractionRing A) I⟩

end GapDifferentIdeals.Proofs
