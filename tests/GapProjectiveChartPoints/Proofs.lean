import GapProjectiveChartPoints.Article

namespace GapProjectiveChartPoints.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,g,n,f,h⟩
  let := g
  exact ProjIsoSpecTopComponent.toSpec_bijective A h (Nat.succ_pos n)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,g,n,f,h⟩
  let := g
  exact (projIsoSpecTopComponent h (Nat.succ_pos n)).inv_hom_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,g,n,f,h⟩
  let := g
  exact Iso.hom_inv_id _⟩

end GapProjectiveChartPoints.Proofs
