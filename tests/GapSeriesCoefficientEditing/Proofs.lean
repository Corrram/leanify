import GapSeriesCoefficientEditing.Article

namespace GapSeriesCoefficientEditing.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ R _ d
  exact congrArg MonoidAlgebra.ofCoeff (Finsupp.erase_eq_update_zero d.2.coeff d.1)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ R _ d
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ R _ d
  exact congrArg AddMonoidAlgebra.ofCoeff (Finsupp.erase_eq_update_zero d.2.coeff d.1)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ R _ d
  rfl⟩

end GapSeriesCoefficientEditing.Proofs
