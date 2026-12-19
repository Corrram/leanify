import GapProjectiveCharts.Article

namespace GapProjectiveCharts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, g, r, s⟩
  exact AlgebraicGeometry.Proj.basicOpen_mul G r s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, g, m, r, hr, hm⟩
  exact (AlgebraicGeometry.projIsoSpec G r hr hm).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, G, g⟩
  rfl⟩

end GapProjectiveCharts.Proofs
