import GapMonoidCoefficientIsomorphisms.Article

namespace GapMonoidCoefficientIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ R _ d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ R _ d
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ R _ d
  exact congrArg (Sigma.mk d.1) ((MonoidAlgebra.supportedEquivFinsupp (R := R) (S := R) d.1).symm_apply_apply d.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ R _ d
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ R _ d
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro M _ R _ d
  exact congrArg (Sigma.mk d.1) ((AddMonoidAlgebra.supportedEquivFinsupp (R := R) (S := R) d.1).symm_apply_apply d.2)⟩

end GapMonoidCoefficientIsomorphisms.Proofs
