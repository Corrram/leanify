import GapSpectrumSpecializationOrders.Article

namespace GapSpectrumSpecializationOrders.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,x,y⟩
  exact (specOrderIsoPrimeSpectrum R).map_rel_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,x,y⟩
  exact (primeSpectrumOrderIsoSpec R).map_rel_iff⟩

end GapSpectrumSpecializationOrders.Proofs
