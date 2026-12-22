import GapSeriesAutomorphismReindexing.Article

namespace GapSeriesAutomorphismReindexing.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ R _ d
  exact MonoidAlgebra.coeff_injective ((MonoidAlgebra.coeff_mapDomainLinearEquiv (R := R) d.1.toEquiv d.2).trans (MonoidAlgebra.coeff_mapDomainAddEquiv d.1.toEquiv d.2).symm)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ R _ d
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ R _ d
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ R _ d
  exact AddMonoidAlgebra.coeff_injective ((AddMonoidAlgebra.coeff_mapDomainLinearEquiv (R := R) d.1.toEquiv d.2).trans (AddMonoidAlgebra.coeff_mapDomainAddEquiv d.1.toEquiv d.2).symm)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro M _ R _ d
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro M _ R _ d
  rfl⟩

end GapSeriesAutomorphismReindexing.Proofs
