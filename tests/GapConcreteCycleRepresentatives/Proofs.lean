import GapConcreteCycleRepresentatives.Article

namespace GapConcreteCycleRepresentatives.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,⟨x,h⟩⟩
  exact S.i_cyclesMk x h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,i,⟨x,h⟩⟩
  exact K.i_cyclesMk x (i+1) ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)) h⟩

end GapConcreteCycleRepresentatives.Proofs
